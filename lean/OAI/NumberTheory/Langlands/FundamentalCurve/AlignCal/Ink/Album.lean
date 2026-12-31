module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.InkCan
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Pivot
import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
Albums and span transport for the Record-PP step of Calibration.

Given an Ink-formatted sector, `Album` is the promise of becoming a
single matching after transfer to the actual stage, with a price
schedule (fee) specified in terms of the noise keys (not the ordered
positions). Rename tags without changing the fee; tensor adds.

`Prints` is a span presentation of a grade sector as an album. Combine
slots by tensor and by postcomposition into the whole display.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

namespace Ink

open CategoryTheory.Langlands

variable [Abel N]

variable {slot : Noise → N}
variable {a b c d : Ctx K}
variable {X Y Z W : (K → Noise) → N}

variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Tensor C]
variable {S : Stage M N C} {O : Oracle S}

variable {A : Ink O.slot a X} {B : Ink O.slot b Y}
variable {U U' : ∀ x, Sb (X x)} {V : ∀ x, Sb (Y x)}

/-- Sector price schedule as a function of noise and the probe on active positions. -/
abbrev Fee (K : Type) := (K → Noise) → (K → ℝ) → ℝ

/-- Single-use sector formatter. Not only honest, but the range where the play
lands in the other theatre is a single matching with prescribed price. -/
def Album (A : Ink O.slot a X) (d : Fee K) : Prop :=
  A.Monic ∧ ∃ p P, O.Plays a.shape A.tail p P ∧
    (∀ x, (A.enter x).range = p (x ∘ a.lab)) ∧
    ∀ x : K → Noise, ∃ m : Matching (a.relabel x),
        P (x ∘ a.lab) = (S.matched m).tensor ⊤ ∧
        ∀ z : K → ℝ, Pivot.invoice M m (z ∘ a.lab) = d x z

namespace Album

variable {d₁ d₂ : Fee K}

theorem honest (h : A.Album d₁) : A.Honest := by
  obtain ⟨mono,p,P,hp,e,_⟩ := h
  exact ⟨mono,p,P,hp,fun x => (Mor.push_top _).trans (e x)⟩

theorem dry (ho : O.Playbook) (Y : N) : (dry (K := K) O.slot Y).Album 0 := by
  refine ⟨.dry _, _, _, ho.top .., fun x => (tLUnit _).inv_epic.range, fun x => ?_⟩
  let e : Ctx.Iso .one (Ctx.one.relabel x) := ⟨.refl _, fun t => nomatch t⟩
  refine ⟨.reindex .unit e, ?_, fun z => ?_⟩

  · change ⊤ = ((e.coh S.slot).hom.push ⊤).tensor ⊤
    rw [Mor.push_top, (e.coh S.slot).hom_epic.range, Sb.top_tensor_top]
  · rw [Pivot.invoice_reindex, Pivot.invoice_unit]; rfl

theorem rename [TensorRightExact C] (ho : O.Playbook) (h : A.Album d₁) (e : a.Iso b) :
    (A.rename e).Album d₁ := by
  obtain ⟨mono,p,P,hp,hq,r⟩ := h
  refine ⟨mono.rename e, _, _, ho.reindex e.equiv hp, fun x => ?_, fun x => ?_⟩
  · dsimp only [Ink.rename]
    rw [Mor.range_seq, Families.reindex_apply_lab, hq]
  · obtain ⟨m, hm, em⟩ := r x
    refine ⟨m.reindex (e.relabel x), ?_, fun z => ?_⟩
    · erw [Families.reindex_apply_lab, hm, Sb.push_tensor, Mor.aid_push]
      change _ = (((e.relabel x).coh S.slot).hom.push (S.matched m)).tensor ⊤
      rw [Ctx.Iso.coh_relabel]; rfl
    · rw [Pivot.invoice_reindex, ← em z]
      have he : (z ∘ b.lab) ∘ (e.relabel x).equiv = z ∘ a.lab :=
        funext fun i => congrArg z (e.lab i)
      rw [he]

theorem push_interchange [TensorRightExact C]
    {P Q R S : C} (p : Sb P) (q : Sb Q) (r : Sb R) (s : Sb S) :
    (tInterchange ..).hom.push ((p.tensor q).tensor (r.tensor s)) =
      (p.tensor r).tensor (q.tensor s) := by
  have h : (p.incl ⊗ₐ q.incl) ⊗ₐ (r.incl ⊗ₐ s.incl) ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (p.incl ⊗ₐ r.incl) ⊗ₐ (q.incl ⊗ₐ s.incl) := by
    unfold tInterchange
    strings
  rw [← p.range_incl, ← q.range_incl, ← r.range_incl, ← s.range_incl]
  simp only [← Mor.range_tensor]
  rw [← Mor.range_seq, h, (tInterchange ..).hom_epic.range_seq]

theorem tensor [TensorExact N] [TensorRightExact C] (ho : O.Playbook)
    (h₁ : A.Album d₁) (h₂ : B.Album d₂) :
    (A.tensor B).Album (d₁ + d₂) := by
  obtain ⟨mono,p,P,hp,hq,r⟩ := h₁
  obtain ⟨mono',p',P',hp',hq',r'⟩ := h₂
  refine ⟨mono.tensor mono', _, _, ho.join hp hp', fun x => ?_, fun x => ?_⟩
  · dsimp only [Ink.tensor]
    rw [Mor.range_seq, Mor.range_tensor, hq, hq']; rfl
  · obtain ⟨m,hm,em⟩ := r x
    obtain ⟨m',hm',em'⟩ := r' x
    let e := Ctx.Iso.relabelPair a b x
    refine ⟨(m.join m').reindex e, ?_, fun z => ?_⟩
    · change (_ ◁ₐ (S.amp.mul _ _).hom).push
        ((tInterchange ..).hom.push
          ((P (x ∘ a.lab)).tensor (P' (x ∘ b.lab)))) =
        ((e.coh S.slot).hom.push ((S.matched m).tensor (S.matched m'))).tensor ⊤
      dsimp only [e]
      erw [hm, hm', push_interchange, Sb.push_tensor,
        Mor.aid_push, Sb.top_tensor_top, Mor.push_top,
        (S.amp.mul ..).hom_epic.range, Ctx.Iso.coh_relabelPair,
        IsoA.refl_hom, Mor.aid_push]
    · rw [Pivot.invoice_reindex, Pivot.invoice_join]
      exact congrArg₂ (· + ·) (em z) (em' z)

end Album

/-- Both arrows of a span through palettes; the target through an album. -/
def Prints (A : Ink O.slot a X) (d : Fee K) (i : ∀ x, Mor (Y x) (X x))
    (p : ∀ x, Mor (Y x) (Z x)) : Prop :=
  ∃ (B : Ink O.slot a Y) (C : Ink O.slot a Z),
    B.Honest ∧ C.Album d ∧ B.Paints A i ∧ B.Paints C p

namespace Prints

variable {i : ∀ x, Mor (Y x) (X x)} {p : ∀ x, Mor (Y x) (Z x)} {f : Fee K}

theorem range (ho : O.Playbook) (h : A.Prints f i p) :
    A.Can (fun x => (i x).range) := by
  obtain ⟨_, _, h, _, hi, _⟩ := h
  exact .range ho hi h

theorem dry {P Q R : N} (ho : O.Playbook) (i : Mor Q P) (p : Mor Q R) :
    (dry (K := K) O.slot P).Prints 0 (fun _ => i) (fun _ => p) :=
  ⟨Ink.dry _ _, Ink.dry _ _, .dry ho _, .dry ho _, .dry _, .dry _⟩

variable [TensorRightExact C]

theorem move (ho : O.Playbook) (h : A.Prints f i p)
    {D : Ink O.slot b W} {g : ∀ x, Mor (X x) (W x)} (hg : A.Paints D g) :
    D.Prints f (fun x => i x ≫ₐ g x) p := by
  obtain ⟨B,C,hB,hC,hi,hp⟩ := h
  obtain ⟨e,_⟩ := (show A.Paints D g from hg)

  refine ⟨B.rename e, C.rename e, hB.rename ho e, hC.rename ho e, ?_, ?_⟩
  · simpa using (Mirrors.rename B e).inv.seq (hi.seq hg)
  · simpa using (Mirrors.rename B e).inv.seq (hp.seq (Mirrors.rename C e).hom)

variable [TensorExact N]

theorem tensor {X' Y' Z' : (K → Noise) → N}
    {A' : Ink O.slot b X'}
    {i' : ∀ x, Mor (Y' x) (X' x)} {p' : ∀ x, Mor (Y' x) (Z' x)} {f' : Fee K}
    (ho : O.Playbook) (h : A.Prints f i p) (h' : A'.Prints f' i' p') :
    (A.tensor A').Prints (f + f') (fun x => i x ⊗ₐ i' x) (fun x => p x ⊗ₐ p' x) := by
  obtain ⟨B,C,hB,hC,hi,hp⟩ := h
  obtain ⟨B',C',hB',hC',hi',hp'⟩ := h'
  exact ⟨B.tensor B', C.tensor C', hB.tensor ho hB', hC.tensor ho hC',
    hi.tensor hi', hp.tensor hp'⟩

theorem array (ho : O.Playbook) (s : Shape)
    {a : s.pos → Ctx K} {X Y Z : s.pos → (K → Noise) → N}
    {A : ∀ j, Ink O.slot (a j) (X j)}
    {i : ∀ j x, Mor (Y j x) (X j x)} {p : ∀ j x, Mor (Y j x) (Z j x)} {f : s.pos → Fee K}
    (h : ∀ j, (A j).Prints (f j) (i j) (p j)) :
    (array s A).Prints (∑ j, f j)
      (fun x => s.map fun j => i j x) (fun x => s.map fun j => p j x) := by
  induction s with
  | one => rw [Fintype.sum_empty]; exact .dry ho (aid (tUnit N)) (aid (tUnit N))
  | leaf =>
    change (A ()).Prints (∑ j : Unit, f j) _ _
    rw [Fintype.sum_unique]
    exact h ()
  | pair s t l r =>
    rw [Fintype.sum_sum_type]
    exact .tensor ho (l (fun j => h (.inl j))) (r (fun j => h (.inr j)))

end Prints

section Pair

variable (O)

def ticket (k l : K) : Fee K :=
  fun x z => Pivot.price (x k) (x l) (z k) (z l)

private def duo (k l : K) : Ink O.slot (.pair (.leaf k) (.leaf l))
    (fun x => (O.pair (x k) (x l)).obj) :=
  ⟨tUnit N, fun x => (O.pair (x k) (x l)).incl ≫ₐ (tRUnit _).inv⟩

variable {O}

private theorem duo_album [TensorRightExact N]
    (ho : O.Playbook) (k l : K) : (duo O k l).Album (ticket k l) := by
  refine ⟨fun x => (Sb.incl_monic _).seq (tRUnit _).inv_monic, _, _,
    ho.pair (tUnit N), fun x => ?_, fun x => ?_⟩
  · dsimp only [duo]
    rw [Mor.range_seq, Sb.range_incl]
    change (tRUnit _).symm.hom.push (O.pair (x k) (x l)) =
      (O.pair (x k) (x l)).tensor ⊤
    exact (tRUnit _).hom_monic.push_injective (by
      rw [← Mor.seq_push, IsoA.symm_hom, IsoA.inv_hom, Mor.aid_push, Sb.runit_push_tensor])
  · refine ⟨(.reindex (.pair (x k) (x l))
      (Ctx.Iso.relabelPair (.leaf k) (.leaf l) x)), ?_, fun z => ?_⟩
    · change (S.pair (x k) (x l)).tensor ⊤ =
        (((Ctx.Iso.relabelPair (.leaf k) (.leaf l) x).coh S.slot).hom.push _).tensor ⊤
      rw [Ctx.Iso.coh_relabelPair, IsoA.refl_hom, Mor.aid_push]
    · rw [Pivot.invoice_reindex, Pivot.invoice_pair]; rfl

theorem Prints.duo [TensorRightExact N] (ho : O.Playbook) (k l : K) :
    ((wet O.slot k).tensor (wet O.slot l)).Prints
      (ticket k l) (fun x => (O.pair (x k) (x l)).incl) (fun _ => aid _) := by
  have h := duo_album ho k l
  refine ⟨_, _, h.honest, h, ?_, .aid _⟩
  refine ⟨.refl _, (tLUnit _).inv, fun x => ?_⟩
  dsimp only [Ink.duo, Ink.tensor, wet]
  rw [Ctx.Iso.coh_refl]
  unfold tInterchange
  strings!

private theorem can_wet_dry (ho : O.Playbook) {P : N} (k : K)
    (R : Families O.slot .leaf P) (hR : ∃ T, O.Plays .leaf P R T) :
    ((wet O.slot k).tensor (dry _ P)).Can (fun x => R (fun _ => x k)) := by
  let A : Ink O.slot (.leaf k) (fun x => O.slot (x k) ⊗ₒ P) := ⟨P, fun _ => aid _⟩
  have h : A.Can (fun x => R (fun _ => x k)) :=
    ⟨R,_,hR.choose_spec,fun _ => Mor.aid_push _⟩
  have f : A.Paints ((wet O.slot k).tensor (dry _ P)) (fun _ => aid _) := by
    refine ⟨(Ctx.Iso.runit _).symm, (tLUnit _).inv, fun x => ?_⟩
    dsimp only [A, Ink.tensor, dry, wet]
    rw [Ctx.Iso.coh_symm, Ctx.Iso.coh_runit]
    unfold tInterchange
    strings!
  simpa using h.push ho f

theorem Can.duoL (ho : O.Playbook) (k : K) (t : Noise) :
    ((wet O.slot k).tensor (Ink.dry _ (O.slot t))).Can (fun x => O.pair (x k) t) :=
  can_wet_dry ho k _ (ho.left t)

theorem Can.duoR (ho : O.Playbook) (t : Noise) (l : K) :
    ((Ink.dry _ (O.slot t)).tensor (wet O.slot l)).Can (fun x => O.pair t (x l)) := by
  have h := can_wet_dry ho l _ (ho.right t)
  have h' := h.push ho (Mirrors.braid ..).inv
  simp only [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push] at h'
  exact h'

omit [Abel N] in
theorem Paints.dries (P Q : N) :
    (Ink.dry (K := K) slot (P ⊗ₒ Q)).Paints ((Ink.dry slot P).tensor (Ink.dry slot Q))
      (fun _ => Langlands.aid _) := by
  refine ⟨(Ctx.Iso.runit _).symm, Langlands.aid _, fun x => ?_⟩
  dsimp only [Ink.tensor, Ink.dry]
  rw [Ctx.Iso.coh_symm, Ctx.Iso.coh_runit]
  unfold tInterchange
  strings!

theorem Prints.dries [TensorRightExact C] (ho : O.Playbook)
    {P Q R T : N} (i : Mor R (P ⊗ₒ Q)) (p : Mor R T) :
    ((Ink.dry (K := K) O.slot P).tensor (Ink.dry O.slot Q)).Prints
      0 (fun _ => i) (fun _ => p) := by
  simpa using (Prints.dry ho i p).move ho (.dries (K := K) P Q)

end Pair
end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
