module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NominalCtrl

/-!
# Control assumptions at a dock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Slice.Test.Fit

variable {I : Type} {u : I → ℝ} {q : I → P3.Stars.Aster ℝ Unit → Prop}
variable {a : ∀ i, Test (q i)}

lemma nominal_skinny (C : Context) (h : Fit u a) (ha : ∀ i, C.stars.Valid (a i).val) :
    Ribbon.Skinny C u (fun i => C.nominal (a i).val) where
  toGeo := h.control.nominal_geo C
  valid i := C.valid_nominal (ha i)
  card := h.card.congr fun i => by rw [C.support_nominal (ha i)]
  scalar _ := rfl
  nonneg _ _ := by rw [C.width_nominal]; exact C.R.b_pos.le
  base_bound := ⟨P2.Pole.width |C.R.ref|,fun _ _ => le_rfl⟩
  mass_bound := h.bounded.imp fun _ b i j hj => by
    rw [C.nominal_mass]
    exact b i j ((C.nominal _).mem_leaves.mp hj)

end BSD.P4.Slice.Test.Fit

namespace BSD.P5.Rack

open P4 P3.Stars Ribbon _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Slice.Test

variable {I J : Type} {M : I → Type}

/-- Price-control assumptions on a family of dock setups.
The price bound will hold on all tests as long as these satisfy `Fit`. -/
structure Tide (C : Context) (u : I → ℝ)
    (p : I → Nat.Primes) (d : ∀ i, M i → Paddle C.R.b)
    (k l : I → ℝ) : Prop where
  prime : ExpLin u (fun i => ((p i).val : ℝ))
  lo : ExpLin u k
  hi : ExpLin u l
  control : Paddle.Control (fun i : Sigma M => u i.1) (fun i => d i.1 i.2)

variable {C : Context} {u : I → ℝ} {p : I → Nat.Primes} {d : ∀ i, M i → Paddle C.R.b}
variable {k l : I → ℝ}

lemma Tide.small (h : Tide C u p d k l) :
    Zone.Small u (fun i => port (p i) (k i) (l i)) :=
  ⟨h.prime,h.lo,h.hi⟩

lemma Tide.comp (h : Tide C u p d k l) (f : J → I) :
    Tide C (u ∘ f) (p ∘ f) (fun j => d (f j)) (k ∘ f) (l ∘ f) :=
  ⟨h.prime.comp f,h.lo.comp f,h.hi.comp f,
    h.control.comp fun j : Σ j, M (f j) => ⟨f j.1,j.2⟩⟩

lemma Tide.mono (h : Tide C u p d k l) {v} (e : Lin v u) :
    Tide C v p d k l :=
  ⟨h.prime.mono e,h.lo.mono e,h.hi.mono e,h.control.mono (e.comp Sigma.fst)⟩

lemma Tide.branch (h : Tide C u p d k l) {r : I → Rack}
    (m : ∀ i, M i) (j t : I → ℝ) (a : ∀ i, Test (r i)) :
    Branch.Ctrl u (fun i => (d i (m i)).branch (j i) (t i)) (fun i => pier C 1 (a i)) :=
  show Branch.Ctrl u _ (fun i => C.nominal (a i).val) from
    (h.control.comp fun i => ⟨i,m i⟩).branch_ctrl C _ j t

lemma skinny {r : I → Rack} (g : ∀ i, Dock C (r i) (p i) (d i))
    {a : ∀ i, Test (r i)} (ha : Fit u a) :
    Ribbon.Skinny C u (fun i => pier C 1 (a i)) :=
  ha.nominal_skinny C fun i => ⟨(a i).axes.trans (g i).axes,(a i).2.1.1.2⟩

lemma pier_width {r : Rack} (x : Wrd Unit) (a : Test r) (j : ℝ) :
    (pier C x a).width j = C.R.b :=
  C.width_nominal a.val j

lemma pier_mass {r : Rack} (x : Wrd Unit) (a : Test r) (j : ℝ) :
    ((pier C x a).star.spoke j).mass = (a.wind j).mass :=
  C.nominal_mass a j

lemma Dock.coincide {r : Rack} {p : Nat.Primes} {N : Type} {d : N → Paddle C.R.b}
    (g : Dock C r p d) (x : Wrd Unit)
    {a b : Test r} (h : a.Critical b C.R.b) :
    Coincide C (pier C x a) (pier C x b) (.finite p) := by
  refine .of_mirror (g.strict x h.le).toLink ?_
  refine (pier_restrict C x h.le).mirror _ rfl ?_ ?_
  · exact fun i hi => funext fun _ => (h.wind ((pier_leaf ..).mp hi)).symm
  intro i hi ni
  rw [pier_width,pier_mass]
  rw [pier_leaf,Test.leaf_iff] at hi ni
  exact (h.mass i hi.1 (fun m => ni ⟨m,hi.2⟩)).symm

lemma pier_sparse {r : Rack} (C : Context) (x : Wrd Unit) {a b : Test r}
    (h : a.Sparse b) :
    ∃ i, ∀ j, j ≠ i → (pier C x a).target j = (pier C x b).target j := by
  obtain ⟨i,e⟩ := h.thin
  refine ⟨i,fun j ne => ?_⟩
  by_cases hj : b.Leaf j
  · rw [target_leaf _ ((pier_leaf ..).mpr (e j ne hj).1),
        target_leaf _ ((pier_leaf ..).mpr hj),pier_mass,pier_mass,(e j ne hj).2]
  · rw [target_off _ (fun m => hj (h.leaf ((pier_leaf ..).mp m))),
        target_off _ (fun m => hj ((pier_leaf ..).mp m)),pier_width,pier_width]

end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
