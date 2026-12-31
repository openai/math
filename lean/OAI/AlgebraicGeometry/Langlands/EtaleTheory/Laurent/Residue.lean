module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Log
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Dlog

/-!
# Log forms restricted to exceptional

On chart indexed by nonempty J, modulo relative forms, log forms of positive
degree encode pairs of forms on the exceptional: horizontal part and residue,
using an index in J. Changing charts, the residue is unaffected; the horizontal
part transforms also with a cross term using the dlog of the ratio.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent

open Forms

variable {K A B ι : Type} [CommRing K] [CommRing A] [CommRing B]
    [DecidableEq ι] [Fintype ι] {f : K →+* A} {g : K →+* B}

local notation "τ" => algebraMap K (Laurent K ι)

structure Window (f : K →+* A) (g : K →+* B) (J : Set ι) where
  j : ι
  hj : j ∈ J
  ρ : A →+* Laurent K ι
  reads : Reads f ρ J
  inject : Function.Injective (map ρ reads.allows)
  q : A →+* B
  t : A
  read_t : ρ t = x K j
  cut : Cut f g q t
  regular : ∃ V : VectorField f, V.v t = 1

namespace Window

variable {J : Set ι} (W : Window f g J)

abbrev tor := map W.ρ W.reads.allows
abbrev exc := map W.q W.cut.allows

def axis : (Laurent K ι)ˣ := (χ_unit K (atom W.j)).unit
lemma axis_val : (W.axis : Laurent K ι) = W.ρ W.t := W.read_t.symm

def δ := dlog τ W.axis

lemma t_delta : W.ρ W.t • W.δ = W.tor (D f W.t) := by
  rw [δ, tor, map_D, ← W.axis_val, smul_dlog]

lemma δ_log : W.δ ∈ log K J 1 := by
  apply (weight_shift W.hj).mpr
  rw [← W.read_t, W.t_delta, tor, map_D, W.read_t, Nat.cast_one, add_neg_cancel]
  exact Dx_weight K J _

def Raw (ω : Forms τ) (x y : Forms g) : Prop :=
  ∃ a b, ω = W.tor a + W.δ * W.tor b ∧ x = W.exc a ∧ y = W.exc b

lemma raw (a b) :
    W.Raw (W.tor a + W.δ * W.tor b) (W.exc a) (W.exc b) :=
  ⟨_, _, rfl, rfl, rfl⟩

lemma tor_raw (a) : W.Raw (W.tor a) (W.exc a) 0 := by
  simpa using W.raw a 0

variable {W} {ω ω' : Forms (algebraMap K (Laurent K ι))} {x x' y y' : Forms g}

lemma Raw.add (h : W.Raw ω x y) (h' : W.Raw ω' x' y') :
    W.Raw (ω+ω') (x+x') (y+y') := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  obtain ⟨a',b',rfl,rfl,rfl⟩ := h'
  rw [add_add_add_comm, ← mul_add, ← map_add, ← map_add, ← map_add, ← map_add]
  exact W.raw _ _

lemma Raw.neg (h : W.Raw ω x y) : W.Raw (-ω) (-x) (-y) := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  rw [neg_add, ← mul_neg, ← map_neg, ← map_neg, ← map_neg, ← map_neg]
  exact W.raw _ _

lemma cut_mul (W : Window f g J) (a b) :
    W.ρ W.t • (W.tor a + W.δ * W.tor b) =
      W.tor (W.t • a + D f W.t * b) := by
  rw [smul_add, ← smul_mul_assoc, W.t_delta, map_add, map_mul, tor, map_form_smul]

lemma smul_inj (W : Window f g J) {α β : Forms τ} (e : W.ρ W.t • α = W.ρ W.t • β) :
    α = β :=
  W.axis.isUnit.smul_left_cancel.mp (W.axis_val.symm ▸ e)

lemma Raw.zero (h : W.Raw 0 x y) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  have eq : W.t • a + D f W.t * b = 0 := W.inject (by
    rw [← W.cut_mul, ← e, smul_zero, map_zero])
  obtain ⟨V,hv⟩ := W.regular
  have z : D f W.t * a = 0 := W.inject (by
    apply W.smul_inj
    rw [map_zero, smul_zero, ← map_form_smul, ← mul_smul_comm,
      eq_neg_of_add_eq_zero_left eq, mul_neg, ← mul_assoc, D_sq,
      zero_mul, neg_zero, map_zero])
  refine ⟨W.cut.residue_unique V hv a 0 (by rw [z, smul_zero]),
    W.cut.residue_unique V hv b (-a) ?_⟩
  rw [smul_neg, eq_neg_iff_add_eq_zero, add_comm]
  exact eq

lemma Raw.unique (h : W.Raw ω x y) (h' : W.Raw ω x' y') :
    x = x' ∧ y = y' := by
  have := h.add h'.neg
  rw [add_neg_cancel, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  exact ⟨sub_eq_zero.mp this.zero.1, sub_eq_zero.mp this.zero.2⟩

variable (W)

lemma pieces {n} (hω : ω ∈ log K J (n+1)) :
    ∃ a ∈ grade f (n+1), ∃ b ∈ grade f n, ω = W.tor a + W.δ * W.tor b := by
  have sh : W.ρ W.t • ω ∈ rel K J (n+1) := by
    rw [W.read_t, rel, sub_eq_add_neg]
    exact (weight_shift W.hj).mp hω
  obtain ⟨c,hc,hz,e⟩ := W.reads.lift_rel W.cut W.hj W.read_t sh
  obtain ⟨a,ha,b,hb,rfl⟩ := W.cut.pieces hc hz
  refine ⟨a,ha,b,hb,W.smul_inj ?_⟩
  rw [W.cut_mul]
  exact e.symm

lemma domain {n} (hω : ω ∈ log K J (n+1)) :
    ∃ x ∈ grade g (n+1), ∃ y ∈ grade g n, W.Raw ω x y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := W.pieces hω
  exact ⟨_,map_mem _ _ ha,_,map_mem _ _ hb,W.raw a b⟩

lemma surj {n} (hx : x ∈ grade g (n+1)) (hy : y ∈ grade g n) :
    ∃ ω ∈ log K J (n+1), W.Raw ω x y := by
  obtain ⟨a,ha,rfl⟩ := surj_grade W.cut.allows W.cut.surj hx
  obtain ⟨b,hb,rfl⟩ := surj_grade W.cut.allows W.cut.surj hy
  refine ⟨_,add_mem (W.reads.lands_log ha) ?_,W.raw a b⟩
  simpa only [log, tor, Nat.cast_add, neg_add, add_comm] using
    mul_weight W.δ_log (W.reads.lands_log hb)

lemma kernel {n} (hω : ω ∈ log K J (n+1)) :
    W.Raw ω 0 0 ↔ ω ∈ rel K J (n+1) := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := W.pieces hω
    obtain ⟨za,zb⟩ := (W.raw _ _).unique h
    refine add_mem (W.reads.lands_rel W.cut _ W.read_t ha za) ?_
    have := mul_weight W.δ_log (W.reads.lands_rel W.cut _ W.read_t hb zb)
    rwa [Nat.add_comm, show -(1:ℕ) + (1-(n:ℤ)) = 1 - ((n+1:ℕ):ℤ) by omega] at this
  · intro h
    obtain ⟨a,_,ha,rfl⟩ := W.reads.lift_rel W.cut W.hj W.read_t h
    simpa [exc,ha] using W.tor_raw a

variable {A' B' : Type} [CommRing A'] [CommRing B']
    {f' : K →+* A'} {g' : K →+* B'} {J' : Set ι}

/-- Cross term under restriction of forms to another chart, with
trivialisations differing by the unit u. -/
lemma Raw.move {W : Window f g J} (h : W.Raw ω x y) (V : Window f' g' J')
    {i : A →+* A'} {k : B →+* B'}
    (hi : Allows f f' i) (hk : Allows g g' k)
    (tor_eq : ∀ a, V.ρ (i a) = W.ρ a)
    (exc_eq : ∀ a, V.q (i a) = k (W.q a))
    (u : A'ˣ) (hu : i W.t = (u : A') * V.t) :
    V.Raw ω (map k hk x + dlog g' (Units.map V.q.toMonoidHom u) * map k hk y)
      (map k hk y) := by
  have t (a) : V.tor (map i hi a) = W.tor a := by
    rw [tor,tor,← map_comp]
    congr 2
    exact RingHom.ext tor_eq
  have e (a) : V.exc (map i hi a) = map k hk (W.exc a) := by
    rw [exc,exc,← map_comp,← map_comp]
    congr 2
    exact RingHom.ext exc_eq
  have d : W.δ = V.tor (dlog f' u) + V.δ := by
    have ratio : W.axis = Units.map V.ρ.toMonoidHom u * V.axis := by
      ext
      rw [Units.val_mul, W.axis_val, V.axis_val, ← tor_eq, hu, map_mul]
      rfl
    rw [δ, ratio, dlog_mul, tor, map_dlog, δ]
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  have := V.raw (map i hi a + dlog f' u * map i hi b) (map i hi b)
  rw [map_add,map_mul,map_add,map_mul,t,t,e,e,add_assoc,← add_mul,← d] at this
  rwa [show dlog g' _ = _ from (map_dlog _ V.cut.allows u).symm]

end Window
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent
