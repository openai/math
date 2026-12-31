module

public import OAI.NumberTheory.Langlands.EN.Emit
public import OAI.NumberTheory.Langlands.EN.LowAll
import OAI.NumberTheory.Langlands.LabLens.Cursor

/-!
# Transfer of control

Additive groups in a label lens have representing operations giving groups
eventually; off the large set we do not assume group structures are available.
Therefore shear gates testing control are represented by gates which are finally
shears. This transfers LowAll and Control.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open EN Lab Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
  {A C : Lab K} {B : ALab K}

namespace EN.UltraTransfer

structure GroupOn (A : Lab K) where
  g : AddCommGroup A
  plus : IsMap (A.prod A) A (fun x => g.add x.1 x.2)
  minus : IsMap A A g.neg

abbrev GroupOn.alab (p : GroupOn A) : ALab K where
  carrier := A
  str := A.str
  addCommGroup := p.g
  plus := p.plus
  minus := p.minus

-- As in LabScale.lift_group (there with globally available fallback groups).
lemma plus_reps (b : E.Cursor B.lab) :
    ∃ ms : (i : I) → (b.seq i).prod (b.seq i) → b.seq i,
      (b.prod b).Reps b (fun x => (x.1 : B) + (x.2 : B)) ms ∧
      ∀ᶠ i in F.U.f, ∃ p : GroupOn (b.seq i), ms i = fun x => p.g.add x.1 x.2 := by
  obtain ⟨m, hm⟩ := (b.prod b).exists_map b ⟨_, B.plus⟩
  obtain ⟨n, hn⟩ := b.exists_map b ⟨_, B.minus⟩
  refine ⟨_, hm, ?_⟩
  let cls : ((i : I) → b.seq i) → B := b.cls
  obtain ⟨z, hz⟩ : ∃ z, cls z = 0 := b.represents.surj _
  have eq {x y} : cls x = cls y ↔ ∀ᶠ i in F.U.f, x i = y i := b.represents.eq_iff
  let a i x y := m i (x, y)
  have ha x y : cls (fun i => a i (x i) (y i)) = cls x + cls y := by
    have h := hm.cls (fun i => (x i, y i))
    rw [LabLens.Cursor.cls_prod] at h
    exact h.symm
  have hn' x : cls (fun i => n i (x i)) = -cls x := (hn.cls x).symm
  have laws : ∀ᶠ i in F.U.f,
      (∀ x y w, a i (a i x y) w = a i x (a i y w)) ∧ (∀ x y, a i x y = a i y x) ∧
      (∀ x, a i (z i) x = x) ∧ (∀ x, a i x (z i) = x) ∧ (∀ x, a i (n i x) x = z i) := by
    simp only [eventually_and, F.U.eventually_forall, ← eq, ha, hn', hz]
    exact ⟨fun _ _ _ => add_assoc .., fun _ _ => add_comm ..,
      fun _ => zero_add _, fun _ => add_zero _, fun _ => neg_add_cancel _⟩
  refine laws.mono ?_
  rintro i ⟨ha, hc, hl, hr, hi⟩
  let : Zero (b.seq i) := ⟨z i⟩
  let : Add (b.seq i) := ⟨a i⟩
  let : Neg (b.seq i) := ⟨n i⟩
  exact ⟨⟨{
    zero := z i
    add := a i
    neg := n i
    add_assoc := ha
    add_comm := hc
    zero_add := hl
    add_zero := hr
    neg_add_cancel := hi
    nsmul := nsmulRec
    zsmul := zsmulRec }, (m i).isMap, (n i).isMap⟩, rfl⟩

lemma shear_reps {a : E.Cursor A} {b : E.Cursor B.lab}
    (f : Map A B.lab) {fs : (i : I) → Map (a.seq i) (b.seq i)}
    (hf : a.Reps b f (fun i => fs i)) :
    ∃ gs : (i : I) → Gate ((a.seq i).prod (b.seq i)) ((a.seq i).prod (b.seq i)),
      (a.prod b).Reps (a.prod b) (shear B f) (fun i => gs i) ∧
      ∀ᶠ i in F.U.f, ∃ p : GroupOn (b.seq i), gs i = shear p.alab (fs i) := by
  obtain ⟨m, hm, hm'⟩ := plus_reps b
  obtain ⟨gs, hg⟩ := (a.prod b).exists_endo (shear B f)
  refine ⟨gs, hg, ?_⟩
  have hs := (a.reps_fst b).pair (hm.comp ((a.reps_snd b).pair (hf.comp (a.reps_fst b))))
  filter_upwards [hg.eventually_fun_eq hs (fun _ => rfl), hm'] with i hi hi'
  obtain ⟨p, hp⟩ := hi'
  refine ⟨p, Gate.ext fun x => ?_⟩
  rw [hi, hp]
  rfl


lemma pull_reps {a : E.Cursor A} {b : E.Cursor B.lab} (c : E.Cursor C)
    (f : Map A B.lab) {fs : (i : I) → Map (a.seq i) (b.seq i)}
    (hf : a.Reps b f (fun i => fs i)) (e : FiberGate B.lab C C) :
    ∃ gs : (i : I) → Gate ((a.seq i).prod (c.seq i)) ((a.seq i).prod (c.seq i)),
      (a.prod c).Reps (a.prod c) (e.pull f).gate (fun i => gs i) ∧
      ∀ᶠ i in F.U.f, ∃ ei : FiberGate (b.seq i) (c.seq i) (c.seq i),
        gs i = (ei.pull (fs i)).gate := by
  obtain ⟨es, he⟩ := (b.prod c).exists_endo e.gate
  obtain ⟨gs, hg⟩ := (a.prod c).exists_endo (e.pull f).gate
  refine ⟨gs, hg, ?_⟩
  have hs := (a.reps_fst c).pair ((b.reps_snd c).comp
    (he.comp ((hf.comp (a.reps_fst c)).pair (a.reps_snd c))))
  filter_upwards [hg.eventually_fun_eq hs (fun _ => rfl), he.eventually_fst (fun _ => rfl)]
    with i hi hi'
  exact ⟨.ofGate (es i) hi', Gate.ext hi⟩

end EN.UltraTransfer

namespace EN.GeoUL

open UltraTransfer

variable {s : ULScale I} {Gs : (i : I) → Geo (F.K i)} {G : Geo K}


public lemma RepAt.lowAll {L : GeoUL E s Gs G} {a : E.Cursor A} {xs x}
    (hx : L.RepAt a xs x) {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t))
    (h : ∀ᶠ i in F.U.f, LowAll (xs i) (ts i)) :
    LowAll x t := by
  intro B f
  obtain ⟨fs, hf⟩ := a.exists_map (E.base B.lab) f
  obtain ⟨gs, hg, hg'⟩ := shear_reps f hf
  have hy := hx.tens (L.anchorAt (E.base B.lab) ht)
  refine ((hy.pushAt _ _ gs hg).congr ?_).unique hy
  filter_upwards [hg', h] with i hi hlow
  obtain ⟨p, hp⟩ := hi
  rw [hp]
  exact hlow p.alab (fs i)

public lemma transferControl (L : GeoUL E s Gs G) [∀ i, Control (Gs i)] :
    Control G where
  bound {A} B {C} f x t e := by
    obtain ⟨xs, hx⟩ := L.exists_rep x
    obtain ⟨fs, hf⟩ := (E.base A).exists_map (E.base B.lab) f
    obtain ⟨gs, hg, hg'⟩ := shear_reps f hf
    obtain ⟨ks, hk, hk'⟩ := pull_reps (E.base C) f hf e
    refine le_of_tendsto_of_tendsto ((hx.tens (L.anchor _ (s.tendsto_T t))).displacement _ ks hk)
      (((hx.tens (L.anchor _ (s.tendsto_T t))).displacement _ gs hg).const_mul 16) ?_
    filter_upwards [hk', hg'] with i hi hi'
    obtain ⟨ei, hei⟩ := hi
    obtain ⟨p, hp⟩ := hi'
    rw [hei, hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Control.bound p.alab (fs i) (xs i) _ ei) (s.D_pos i).le

end EN.GeoUL

end OAI.NumberTheory.Langlands
