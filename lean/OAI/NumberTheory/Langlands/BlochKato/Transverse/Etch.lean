module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Optics

/-!
# Zero-defect rigidity in one gap

Assume shifted rectangular areas hold, and each step defect
(including after shifts) vanishes. Then jet exactness holds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {n : ℕ}


variable {g : Gap F} {p : Nat.Primes} {V : F → F}

namespace Etches

lemma mono (h : Etches F p V) : Monotone V := by
  cases h
  · exact F.rect_mono ..
  · exact F.triangle_mono ..

lemma le (h : Etches F p V) (x) : V x ≤ x := by
  cases h with
  | rect _ _ ha hb => exact F.rect_le _ ha hb x
  | triangle => exact F.triangle_le ..

lemma area (h : Etches F p V) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {x r}, Film g p x r →
      g x (V x) = ENNReal.ofReal (r*a) := by
  cases h with
  | rect w h hw hh =>
    exact ⟨_,mul_nonneg hw hh,fun f => by rw [← mul_assoc,f.rect hw hh]⟩
  | triangle s t hs ht =>
    exact ⟨t^2/(2*s), by positivity, fun f => by rw [← mul_div_assoc, f.triangle hs ht]⟩

lemma join (h : Etches F p V) {x r} (f : Film g p x r) {u}
    (ok : ∀ {a b}, (∀ y, F.monoCut p a b y ≤ V y) → g (F.monoCut p a b x) u = 0) :
    g (V x) u = 0 := by
  cases h with
  | rect => exact g.sup_zero.mpr ⟨ok (fun _ => le_sup_left),ok (fun _ => le_sup_right)⟩
  | triangle _ _ hs ht =>
    exact f.triangle_le hs ht fun ha hb e => ok (F.monoCut_le_triangle _ _ ha hb e.ge)

lemma rep [F.Sound] [BasicAPI] (h : Etches F p V) (x) :
    F.rep x ≤ V (F.rep x) := by
  have : ∃ a b, F.monoCut p a b (F.rep x) ≤ V (F.rep x) := by
    cases h with
    | rect a => exact ⟨a,0,le_sup_left⟩
    | triangle _ t _ ht => exact ⟨t,0,F.monoCut_le_triangle _ _ ht le_rfl (by simp) _⟩
  obtain ⟨_,_,le⟩ := this
  rwa [monoCut,F.basic.cut_rep] at le

end Etches

structure Aligned (g : Gap F) (p : Nat.Primes) (M : F.Model) (C : FlagChain F.Generic n)
    (mass : ℝ) : Prop where
  bands (j) : Film g p (M.tip (C.cut j)) (rk (C.cut j) * mass)
  steps (i) : Film g p (M.sect (C.lo i) (C.hi i)) (C.mass i * mass)
  whole (i a b) : g (F.monoCut p a b (M.sect (C.lo i) (C.hi i)))
    (F.monoCut p a b (M.sect ⊥ (C.hi i) ⊔ F.rep (C.lo i))) = 0

namespace Aligned
variable [F.Sound] [AxisAPI] [BasicAPI]
  {M : F.Model} {C : FlagChain F.Generic n} {m : ℝ}

lemma bridge (k : Aligned g p M C m) (h : Etches F p V) (i) :
    g (V (M.sect (C.lo i) (C.hi i))) (V (M.tip (C.hi i)) ⊔ F.rep (C.lo i)) = 0 := by
  refine h.join (k.steps i) fun proj => g.zero_trans (k.whole i _ _) (g.zero ?_)
  rw [OrderIso.map_sup,sect_tip]
  exact sup_le_sup (proj _) (by rw [monoCut,F.basic.cut_rep])

lemma jet (k : Aligned g p M C m) (h : Etches F p V) (i) :
    JetExact V (M.tip (C.lo i)) (M.tip (C.hi i)) (M.sect (C.lo i) (C.hi i)) (fun x y => g x y = 0) := by
  let x := M.tip (C.lo i)
  let y := M.tip (C.hi i)
  let z := M.sect (C.lo i) (C.hi i)
  let u := F.rep (C.lo i)
  have xy : x ≤ y := M.tip_mono (C.le i)
  have yz : y ≤ z := (M.sect_tip _).ge.trans (sect_mono le_rfl bot_le le_rfl)
  have uz : u ≤ V z := (h.rep _).trans (h.mono (M.sect_lower (C.le i)))
  have dian : ding g M (C.lo i) (C.hi i) = 0 := by simpa [ding] using k.whole i 0 0
  have v := k.bridge h i
  refine ⟨⟨h.le _,h.le _,h.le _⟩,⟨xy,h.mono xy,yz,h.mono yz⟩, inf_le_right.trans uz, ?_, ?_, ?_⟩
  · have eq := fragment_split M g (C.le i) (V y)
    rw [dian,zero_add,fragment,inf_of_le_left (h.le y),
      g.congr_right (g.zero (sup_le (h.mono yz) uz)) v] at eq
    obtain ⟨a,ha,w⟩ := h.area (g := g)
    let X := k.bands i.castSucc
    let Y := k.bands i.succ
    let Z := k.steps i
    have fy : g y (V y) ≠ ⊤ := (w Y).symm ▸ ENNReal.ofReal_ne_top
    refine (ENNReal.add_right_inj fy).mp ?_
    rw [add_zero]
    conv_lhs => rw [eq,add_assoc, ← g.split x (h.mono xy)]
    erw [w Z,w X,w Y, ← ENNReal.ofReal_add (mul_nonneg Z.nonneg ha)
      (mul_nonneg X.nonneg ha), ← add_mul, ← add_mul, FlagChain.mass, FlagChain.lo,
      sub_add_cancel]
    rfl
  · change g (y ⊓ V z) (x ⊔ V y) = 0
    have le : (V y ⊔ u) ⊓ y ≤ x ⊔ V y := by
      rw [sup_inf_assoc_of_le u (h.le _),sup_comm x]
      exact sup_le_sup le_rfl (le_inf (inf_le_right.trans (M.tip_le _)) inf_le_left)
    refine g.zero_trans (g.inf_zero.mpr ⟨?_,g.zero inf_le_left⟩) (g.zero le)
    exact g.zero_trans (g.zero inf_le_right) v
  · rw [ding,sect_tip] at dian
    exact g.zero_trans dian (g.zero (sup_le_sup le_rfl uz))

lemma sharp (k : Aligned g p M C m) (h : Etches F p V) :
    Sharp M C V (fun x y => g x y = 0) := by
  have lift j : g (V M.val ⊓ M.tip (C.cut j)) (V (M.tip (C.cut j))) = 0 := by
    induction j using Fin.reverseInduction with
    | last =>
      simp
      exact g.zero inf_le_left
    | cast i ih =>
      refine g.zero_trans (g.inf_zero.mpr ⟨g.zero inf_le_right, ?_⟩) (k.jet h i).inject
      exact g.zero_trans (g.zero (inf_le_inf le_rfl (M.tip_mono (C.le i)))) ih
  refine ⟨k.jet h, fun i => ⟨g.sup_zero.mpr ⟨?_,?_⟩,g.zero_trans (k.bridge h i) ?_⟩⟩
  · exact g.zero_trans (lift i.succ) (g.zero (k.jet h i).map.2.2.2)
  · exact g.zero ((h.rep _).trans (h.mono (M.sect_lower (C.le i))))
  · exact g.zero (sup_le_sup (le_inf (h.mono (M.tip_le _)) (h.le _)) le_rfl)
