module

public import OAI.NumberTheory.BSD.C07.Spin.Push
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Limits of Voices

Over a family of stages, use transports as in `OAI.NumberTheory.BSD.Cat.Ultra`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


open Filter
open Transport
variable {ι : Type} {C : ι → Stage} {D : Stage} {E : Geo}
variable {P : Transport C D}
variable {K : ∀ i, (C i).Scalars Kalg} {L : D.Scalars Kalg}
variable {a b : Axis} {p q r : Set ℚ}

section

variable {X X' : ∀ i, ℚ → (C i).Obj} {Y Y' : ℚ → D.Obj}
variable {v : ∀ i, Voice (X i)} {v' : ∀ i, Voice (X' i)}
variable {w : Voice Y} {w' : Voice Y'}
variable {l : ∀ d ∈ p, P.Link (fun i => X i d) (Y d)}
variable {l' : ∀ d ∈ p, P.Link (fun i => X' i d) (Y' d)}


structure Ties (E : Geo) (a : Axis) (p : Set ℚ)
    (v : ∀ i, Voice (X i)) (w : Voice Y)
    (l : ∀ d ∈ p, P.Link (fun i => X i d) (Y d)) : Prop where
  op {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (a.w (d'-d))) :
    (l d hd).relHom (l d' hd') (fun i => (v i).op d d' s) (w.op d d' s)

/-- Fill in out-of-domain values (typically arrows) by zero. -/
def guarded (p : Prop) {T : Type*} [Zero T] (f : p → T) : T :=
  @dite T p (Classical.propDecidable p) f (fun _ => 0)

theorem guarded_eq {p : Prop} (hp : p) {T : Type*} [Zero T] (f : p → T) :
    guarded p f = f hp := dite_eq_left hp

/-- Transport the actions. -/
def takeVoice (v : ∀ i, Voice (X i))
    (l : ∀ d ∈ p, P.Link (fun i => X i d) (Y d)) : Voice Y where
  op d d' s := guarded (d ∈ p ∧ d' ∈ p) fun h =>
    (l d h.1).map (l d' h.2) fun i => (v i).op d d' s

theorem ties_takeVoice : Ties E a p v (takeVoice v l) l where
  op hd hd' _ := by
    dsimp [takeVoice]
    rw [guarded_eq ⟨hd,hd'⟩]
    exact Link.rel_map ..

namespace Ties

theorem mono (h : Ties E a p v w l) (sub : q ⊆ p) :
    Ties E a q v w (fun d hd => l d (sub hd)) where
  op hd hd' := h.op (sub hd) (sub hd')

theorem shift (h : Ties E a p v w l) (s) :
    Ties E a {d | d+s ∈ p} (fun i => (v i).shift s) (w.shift s)
      (fun d hd => l (d+s) hd) where
  op hd hd' hs := h.op hd hd' (by rwa [add_sub_add_right_eq_sub])

theorem tensRight [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
    (h : Ties E a p v w l)
    {N : ∀ i, (C i).Obj} {M : D.Obj} (m : P.Link N M) :
    Ties E a p (fun i => (v i).push (N i).tensRight) (w.push M.tensRight)
      (fun d hd => (l d hd).tens m) where
  op hd hd' hs := (h.op hd hd' hs).tens m.rel_id

theorem inter (h : Ties E a p v w l) (h' : Ties E a p v' w' l')
    {f : ∀ i d, X i d ⟶ₒ X' i d} {g : ∀ d, Y d ⟶ₒ Y' d}
    (hv : ∀ i, (v i).Intertwines (v' i) E a p (f i))
    (hf : ∀ d (hd : d ∈ p), (l d hd).relHom (l' d hd) (fun i => f i d) (g d)) :
    w.Intertwines w' E a p g := by
  intro d hd d' hd' s hs
  exact ((hf d' hd').comp (h.op hd hd' hs)).congr_eq ((h'.op hd hd' hs).comp (hf d hd))
    fun i => hv i hd hd' hs

theorem pre (h : Ties E a p v w l)
    {f : ∀ i d, X' i d ⟶ₒ X i d}
    (hf : ∀ i, (v' i).Intertwines (v i) E a p (f i))
    (bij : ∀ i d, d ∈ p → Bijective (f i d)) :
    Ties E a p v' w
      (fun d hd => (l d hd).pre fun i => ⟨f i d, bij i d hd⟩) where
  op {d d'} _ hd hd' hs := by
    let e (d) (hd : d ∈ p) (i) : X' i d ≅ₒ X i d := ⟨f i d,bij i d hd⟩
    apply ((l d' hd').rel_pre (e d' hd')).hom.of_comp_injective (Iso.injective _)
    exact ((h.op hd hd' hs).comp ((l d hd).rel_pre (e d hd)).hom).congr
      fun i => (hf i hd hd' hs).symm

variable [P.Exact] [D.Strict] {u : Ultrafilter ι}

private theorem lim_short (lim : P.Limit u)
    {V W Z : ∀ i, (C i).Obj} {A B M : D.Obj}
    {l : P.Link V A} {m : P.Link W B} {n : P.Link Z M}
    {f g f₀ g₀}
    (hf : l.relHom m f f₀) (hg : m.relHom n g g₀)
    (h : ∀ᶠ i in (u : Filter ι), (f i).Short (g i)) :
    f₀.Short g₀ :=
  ⟨lim.injective hf (h.mono fun _ e => e.1),
    lim.eq hf.range hg.ker (h.mono fun _ e => e.2.1),
    lim.surjective hg (h.mono fun _ e => e.2.2)⟩

variable [MarkAPI]

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

theorem valid (h : Ties E a p v w l) (lim : P.Limit u) (lin : P.Linear K L)
    (hv : ∀ᶠ i in (u : Filter ι), (v i).Valid E (K i) a p) :
    w.Valid E L a p where
  div := hv.exists.choose_spec.div
  nonempty := hv.exists.choose_spec.nonempty
  upper := hv.exists.choose_spec.upper
  one hd := lim.hom_eq (h.op hd hd Voice.one_mem) (l _ hd).rel_id
    (hv.mono fun i hi => hi.one hd)
  add hd hd' hs ht :=
    lim.hom_eq (h.op hd hd' (Submodule.add_mem _ hs ht))
      ((h.op hd hd' hs).add (h.op hd hd' ht)) (hv.mono fun i hi => hi.add hd hd' hs ht)
  smul hd hd' r hs :=
    lim.hom_eq (h.op hd hd' (Submodule.smul_mem _ r hs)) (lin.rel_act r (h.op hd hd' hs))
      (hv.mono fun i hi => hi.smul hd hd' r hs)
  mul hd hd' hd'' ht hs :=
    lim.hom_eq (h.op hd hd'' (Voice.mul_mem ht hs))
      ((h.op hd' hd'' ht).comp (h.op hd hd' hs))
      (hv.mono fun i hi => hi.mul hd hd' hd'' ht hs)
  basic {d} hd := by
    have upper := hv.exists.choose_spec.upper
    have hb : d+2 ∈ p := upper (le_add_of_nonneg_right zero_le_two) hd
    have hc : d+2+2 ∈ p := upper (le_add_of_nonneg_right zero_le_two) hb
    let m := l _ hb
    exact lim_short lim
      ((h.op hd hb Voice.basic_mem₁).prod (h.op hd hb Voice.basic_mem₂))
      (((h.op hb hc Voice.basic_mem₂).neg.comp (m.rel_fst m)).add
        ((h.op hb hc Voice.basic_mem₁).comp (m.rel_snd m)))
      (hv.mono fun i hi => hi.basic hd)

omit [MarkAPI] in
private theorem min_mem {x y : ℚ} (hx : x ∈ p) (hy : y ∈ p) : min x y ∈ p :=
  (le_total x y).elim (fun h => (min_eq_left h).symm ▸ hx) (fun h => (min_eq_right h).symm ▸ hy)

/-- The finite actions need only be valid far out, separately
for each lower bound in the domain. -/
theorem valid_tail (h : Ties E a p v w l) (lim : P.Limit u) (lin : P.Linear K L)
    (ne : p.Nonempty) (up : IsUpperSet p)
    (hv : ∀ d ∈ p, ∀ᶠ i in (u : Filter ι), (v i).Valid E (K i) a (Set.Ici d)) :
    w.Valid E L a p :=
  have tail {d} (hd : d ∈ p) : w.Valid E L a (Set.Ici d) :=
    (h.mono (fun ⦃_⦄ he => up he hd)).valid lim lin (hv d hd)
  { div := (tail ne.choose_spec).div
    nonempty := ne
    upper := up
    one hd := (tail hd).one Set.self_mem_Ici
    add hd he := (tail (min_mem hd he)).add (Set.mem_Ici.mpr (min_le_left ..)) (Set.mem_Ici.mpr (min_le_right ..))
    smul hd he := (tail (min_mem hd he)).smul (Set.mem_Ici.mpr (min_le_left ..)) (Set.mem_Ici.mpr (min_le_right ..))
    mul hd he hf := (tail (min_mem hd (min_mem he hf))).mul (Set.mem_Ici.mpr (min_le_left ..))
      (Set.mem_Ici.mpr (le_trans (min_le_right ..) (min_le_left ..)))
      (Set.mem_Ici.mpr (le_trans (min_le_right ..) (min_le_right ..)))
    basic hd := (tail hd).basic Set.self_mem_Ici }

end Ties
end

variable {X X' : ∀ i, ℚ → ℚ → (C i).Obj} {Y Y' : ℚ → ℚ → D.Obj}
variable {v : ∀ i, Duet (X i)} {v' : ∀ i, Duet (X' i)}
variable {w : Duet Y} {w' : Duet Y'}
variable {l : ∀ d ∈ p, ∀ e ∈ r, P.Link (fun i => X i d e) (Y d e)}

/-- Links respecting the actions of a Duet. -/
structure Ties₂ (E : Geo) (a b : Axis) (p r : Set ℚ)
    (v : ∀ i, Duet (X i)) (w : Duet Y)
    (l : ∀ d ∈ p, ∀ e ∈ r, P.Link (fun i => X i d e) (Y d e)) : Prop where
  fst {e} (he : e ∈ r) : Ties E a p (fun i => (v i).a e) (w.a e) (fun d hd => l d hd e he)
  snd {d} (hd : d ∈ p) : Ties E b r (fun i => (v i).b d) (w.b d) (l d hd)

namespace Ties₂

theorem mono (h : Ties₂ E a b p r v w l) {s} (hp : q ⊆ p) (hr : s ⊆ r) :
    Ties₂ E a b q s v w (fun d hd e he => l d (hp hd) e (hr he)) where
  fst he := (h.fst (hr he)).mono hp
  snd hd := (h.snd (hp hd)).mono hr

theorem pre (h : Ties₂ E a b p r v w l)
    {f : ∀ i d e, X' i d e ⟶ₒ X i d e}
    (hf : ∀ i, (v' i).Intertwines (v i) E a b p r (f i))
    (bij : ∀ i, ∀ d ∈ p, ∀ e ∈ r, Bijective (f i d e)) :
    Ties₂ E a b p r v' w (fun d hd e he => (l d hd e he).pre fun i =>
      ⟨f i d e, bij i d hd e he⟩) where
  fst he := (h.fst he).pre (fun i => (hf i).a he) (fun i _ hd => bij i _ hd _ he)
  snd hd := (h.snd hd).pre (fun i => (hf i).b hd) (fun i => bij i _ hd)

theorem compare (h : Ties₂ E a b p r v w l)
    {m : ∀ d ∈ p, ∀ e ∈ r, P.Link (fun i => X i d e) (Y' d e)}
    (k : Ties₂ E a b p r v w' m) :
    ∃ f, w.Intertwines w' E a b p r f ∧ ∀ d ∈ p, ∀ e ∈ r, Bijective (f d e) := by
  let f (d e) : Y d e ⟶ₒ Y' d e := guarded (d ∈ p ∧ e ∈ r) fun h =>
    ((l d h.1 e h.2).mapIso (m d h.1 e h.2) (fun _ => .refl _)).hom
  have rel (d hd e he) :
      (l d hd e he).relHom (m d hd e he) (fun i => (X i d e).id) (f d e) := by
    dsimp only [f]; rw [guarded_eq ⟨hd,he⟩]
    exact (Link.rel_mapIso _ _ (fun _ => .refl _)).hom
  refine ⟨f, ⟨fun he => (h.fst he).inter (k.fst he) (fun _ => .refl) (fun _ hd => rel _ hd _ he),
    fun hd => (h.snd hd).inter (k.snd hd) (fun _ => .refl) (rel _ hd)⟩, ?_⟩
  intro d hd e he
  dsimp only [f]; rw [guarded_eq ⟨hd,he⟩]
  exact Iso.bijective _

end Ties₂
end OAI.NumberTheory.BSD.Spin
