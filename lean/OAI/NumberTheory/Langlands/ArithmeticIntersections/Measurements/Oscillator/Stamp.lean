module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackPorts

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

@[simp] lemma Rack.pull_nil {L' : Type} (g : L' → L) :
    (Rack.nil : Rack s p L).pull g = .nil :=
  Rack.map_nil (·.pull g)

@[simp] lemma Rack.rename_nil (e : Equiv.Perm Var) :
    (Rack.nil : Rack s p L).rename e = .nil :=
  Rack.map_nil (·.rename e)

lemma Rack.pull_join {L' : Type} (g : L' → L) (R S : Rack s p L) :
    (R.join S).pull g = (R.pull g).join (S.pull g) :=
  R.map_join S (·.pull g)

namespace Stamp

@[simp] lemma pull_one {L' : Type} (g : L' → L) :
    (one : Stamp s p N L).pull g = .one := by
  simp [pull, one]
  rfl

lemma pull_single {L' I : Type} [Finite I] (g : L' → L)
    (x : Book N) (score : I → ℝ) (v : L → I → s.ι → Poly p Var) :
    (single x score v).pull g = .single x score (v ∘ g) := by
  simp [pull, single]

lemma rename_single {I : Type} [Finite I] (e : Equiv.Perm Var)
    (x : Book N) (score : I → ℝ) (v : L → I → s.ι → Poly p Var) :
    (single x score v).rename e =
      .single x score (fun l t i => MvPolynomial.rename e (v l t i)) := by
  simp [rename, single]

variable {M : Osc p L} {T U : Stamp s p N L}
variable {N' N'' L' L'' : Type}

@[simp] lemma legal_one : (one : Stamp s p N L).Legal M :=
  ⟨Rack.legal_nil M, fun _ _ ↦ Osc.legal_one⟩

lemma Legal.pair (h : T.Legal M) (h' : U.Legal M) : (T.pair U).Legal M :=
  ⟨(Rack.legal_join ..).mpr ⟨h.1, h'.1⟩, fun l t ↦ (h.2 l t.1).mul (h'.2 l t.2)⟩

lemma Legal.pull (h : T.Legal M) (f : L' → L) :
    (T.pull f).Legal (M.pull f) :=
  ⟨h.1.pull f, fun _ t ↦ h.2 _ t⟩

lemma Legal.rename (h : T.Legal M) (hm : M.Valid) (e : Equiv.Perm Var) :
    (T.rename e).Legal (M.rename e) :=
  ⟨h.1.rename hm e, fun l t ↦ (h.2 l t).rename hm e⟩

lemma Legal.extend (h : T.Legal M) {M' : Osc p L} (hs : M.Sub M')
    (hm : M.Valid) (hm' : M'.Valid) : T.Legal M' :=
  ⟨h.1.extend hs hm hm', fun l t ↦ (h.2 l t).extend hs hm hm'⟩

@[simp] lemma legal_move (g : Book N → Book N') : (T.move g).Legal M ↔ T.Legal M :=
  Iff.rfl

@[simp] lemma legal_shift (c : ℝ) : (T.shift c).Legal M ↔ T.Legal M := Iff.rfl

variable (T U) (e e' : Equiv.Perm Var) (f : L' → L) (g : L'' → L')

lemma rename_pull : (T.pull f).rename e = (T.rename e).pull f := rfl

lemma pull_pair : (T.pair U).pull f = (T.pull f).pair (U.pull f) :=
  congrArg _ (Rack.map_join _ _ _)

lemma pull_comp : T.pull (f ∘ g) = (T.pull f).pull g := rfl

lemma rename_refl : T.rename (.refl _) = T := by
  unfold rename
  simp [Rack.rename_refl]

lemma rename_trans :
    T.rename (e.trans e') = (T.rename e).rename e' := by
  unfold rename
  simp only [MvPolynomial.rename_rename, Rack.rename_trans]
  rfl

lemma rename_pair :
    (T.pair U).rename e = (T.rename e).pair (U.rename e) := by
  unfold rename pair
  congr 1
  · funext l t i
    simp
  · exact Rack.map_join ..

variable {T}

lemma Legal.rename_congr (h : T.Legal M) (hm : M.Valid) (he : Set.EqOn e e' M.dom) :
    T.rename e = T.rename e' :=
  congrArg₂ (Stamp.mk T.tag) (funext fun l ↦ funext fun t ↦ funext fun i ↦
    ((h.2 l t).dom hm i).rename_congr he) (h.1.rename_congr hm he)

lemma Legal.rename_self (h : T.Legal M) (hm : M.Valid) (he : Set.EqOn e id M.dom) :
    T.rename e = T :=
  (h.rename_congr e (.refl _) hm he).trans (rename_refl T)

lemma Legal.tile_dom (h : T.Legal M) (hm : M.Valid) (l t i y x) :
    Uses (T.tile l t i y x) M.dom :=
  ((h.2 l t).dom hm i).mul (h.1.dom hm l i y x)

variable (T)

lemma tile_rename (l t i y x) :
    (T.rename e).tile l t i y x = MvPolynomial.rename e (T.tile l t i y x) := by
  rw [tile, tile, map_mul, Rack.val_rename]

lemma tile_pair :
    ∃ (a : Iso (T.pair U).rack.src (T.rack.src ⊗ᵦ U.rack.src))
      (b : Iso (T.pair U).rack.dst (T.rack.dst ⊗ᵦ U.rack.dst)), ∀ l t i y x,
    (T.pair U).tile l t i y x =
      T.tile l t.1 i (b.row i y).1 (a.row i x).1 * U.tile l t.2 i (b.row i y).2 (a.row i x).2 := by
  obtain ⟨a, b, h⟩ := T.rack.join_ports U.rack
  refine ⟨a, b, fun l t i y x => ?_⟩
  unfold tile
  change (_ * _) * (T.rack.join U.rack).val _ _ _ _ = _
  rw [h]
  exact mul_mul_mul_comm ..

lemma tile_nil (hn : T.rack = .nil) (l t i y x) :
    T.tile l t i y x = T.val l t i := by
  unfold tile
  revert y x
  rw [hn]
  simp

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
