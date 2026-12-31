module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymPowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Single
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawXPG.RawPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Skin.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch.EtchWitness

/-!
Single bath: interface to coupons; bare-wire operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout

open Filter Real Tensor Tri Coupon Separation
open scoped Classical

variable {F D : Type} [Field F] {P : Price ℂ F}

def land (P : Price ℂ F) := Runway.standard.ofPrice P

abbrev leaf (D : Type) : Format ℂ D := .single Complex.I

theorem desk [RawXPG] [VolXAPI] (hp : P.MetricLaw .trivial) :
    Desk (land P) (leaf D) 1 :=
  let hr := VolXAPI.price Runway.standard_iso hp rfl
  ⟨hr.law, RawXPG.price Runway.standard_iso hp,
   _, hr.reserve _ _ ((Runway.cover_single Runway.standard_dist).2 P _ hp rfl),
   single_support _⟩

section ToSupply

/-- Call model at zero strike, for cube. -/
def same (x _ : ℝ) := x

variable {B : Type} {a : Assay F B} {N : Fabric a.C}
variable {p : B → ℕ+} {b : B} {S₀ : Sheet F}
variable {s : ℝ}

private theorem bound {h : S₀.Sym a p} (r : h.volume.Realization) (hs : 0 < s) :
    DyadBound N r s {0} same := by
  rintro Z x y _ _ e xy yx _ rfl ε hε
  simp only [same, mul_zero, Skin.shift_zero]
  by_contra! often
  have hh := r.cube y x e yx xy (dist (r.point x) (r.point y) + s*ε)
    (often.mono fun k hk ↦ le_trans (by apply le_of_eq; field_simp) hk.le)
  rw [dist_comm] at hh
  exact (not_lt_of_ge hh) (lt_add_of_pos_right _ (by positivity))

variable [Fintype D] [NumberField F] [QLinear N.C]
variable {R C I : Type} [Fintype R] [Nonempty R] [Fintype C]
variable {M H δ μ : ℝ} {A : Tri F R D C}
variable {σ : I → Equiv.Perm R} {Gates : Finset (MatIso R R)}

theorem supply [SymPowerAPI] (hs : 0 < s) (d : Desk (land P) (leaf D) 1)
    (w : Wins (land P) (leaf D) A σ Gates M s H δ μ)
    {L m} {γ H' c ε} {g : Finset (MatIso (Words L m) (Words L m))}
    (go : ∀ {T : LMS N.C} {Z : Row N.C} {x y : T (Z.reps R)},
        Hits (land P) (leaf D) A σ Gates M s H δ μ {0} same x y →
        Achievement T γ H' c ε g)
    (raw : ∀ K, S₀.raw K = Raw.ofPrice P)
    (z : N.State (a.bath b)) (card : (p b).val = Fintype.card D) :
    SeedSupply S₀ N p b γ H' c ε g := by
  obtain ⟨R', C', i, j, k, X, full, win⟩ := w
  let v : Skin N p b D :=
    ⟨z, (Fintype.equivFinOfCardEq card.symm).trans (a.bathTape p b)⟩
  obtain ⟨x,hx⟩ := v.print_exists full
  refine ⟨_, x, v.bath R', hx.etch.small, ?_⟩
  intro h dom touch r T e rich
  change Skin.Rich r e at rich
  have ceiling : v.Ceiling (land P) (leaf D) h := by
    intro R _ _ _ _ _ y hy
    exact (hy.etch.vol raw).ge.trans (dom y 1 (by rw [pow_one]; exact v.bath R))
  suffices (rich.light ceiling).Good s {0} same X by
    obtain ⟨_, _, t⟩ := win (rich.light ceiling) (show Gentle same from fun _ _ _ _ _ _ h _ ↦ h) this
    exact go t
  apply rich.good ceiling d (bound r hs) hx (touch.trans (hx.etch.vol raw))
  rintro Y y hy k _ rfl
  simp only [mul_zero, neg_zero, Skin.shift_zero, Tri.shift_zero, leaf, single_pi]
  exact SymPowerAPI.lower raw h (by rw [(v.bath R').grade_eq]; exact dom) hy.etch hx.etch k

end ToSupply

variable [Fintype D] [Nonempty D]

theorem sound : (bare F D).Sound := by
  refine ⟨inferInstance, fun (i,j) ↦ ⟨fun b c ↦ if b=j then if c=i then 1 else 0 else 0,
    fun (x,y) ↦ ?_⟩⟩
  simp [bare, mul_ite]

omit [Nonempty D] in
theorem bare_free [CharZero F] (g : MatIso D D) :
    ((bare F D).gate (g.kronecker (.refl D))).Free (bare F D) := by
  refine ⟨g.mat.map (Rat.castHom F), ?_, fun _ _ _ ↦ le_rfl⟩
  ext ⟨⟨x,y⟩,b⟩ j
  simp [gate, row, bare, Matrix.mul_apply, MatIso.mat_kronecker, mul_ite, ite_mul]
  by_cases hy : y = b <;> simp [MatIso.mat_refl, hy]

theorem wire (d : Desk (land P) (leaf D) 1) (J : Type) [Fintype J] [DecidableEq J] :
    (land P).val (.pi fun _ ↦ leaf D) (((bare F D).pow J).cat
         (((bare F D).move (Equiv.prodComm ..)).pow J)) =
      (swapWire F (J → D)).vol P := by
  let e := (Equiv.arrowProdEquivProdArrow J (fun _ ↦ D) (fun _ ↦ D)).trans (Equiv.prodComm ..)
  rw [← (d.power J).reindex ((sound.pow J).cat _) e (.refl _), leaf, single_pi]
  change (move _ e).vol P = _
  rw [move_cat, swapWire]
  congr 2
  all_goals
    refine Tri.ext (Matrix.ext ?_) ?_
    · rintro ⟨⟨x,y⟩,b⟩ j
      simp [move, reindex, pow, bare, twoWire, e, Finset.prod_boole, funext_iff,
        forall_and, and_comm]
    · funext i
      simp [move, reindex, pow, bare, twoWire]

variable [CharZero F] {C k l : ℝ} {g : MatIso (D × D) (D × D)}
variable (d : Desk (land P) (leaf D) 1)

include d

omit [Nonempty D] in
private theorem upper {K} [Fintype K] {X : Tri F (D × D) D K} {t : ℝ}
    (r : TestBound D P C g k) (hl : 1 ≤ l) (hx : X.Sound)
    (hx' : X.Free (test F g t (2 * log (Fintype.card D) - (k/l - t)))) :
    (land P).val (leaf D) X ≤ 2*C*l * exp ((k/l - t)/(C*l)) := by
  refine (d.mono hx hx').trans ((r _ _ l hl).trans ?_)
  rw [sub_sub_cancel]
  exact le_of_eq (by ring)

theorem call_bound (r : TestBound D P C g k) (hl : 1 ≤ l) (t : ℝ) :
    (land P).val (leaf D) ((bare F D).cat (((bare F D).gate g).shift (-t))) ≤
      2*C*l * exp ((k/l - t)/(C*l)) :=
  upper d r hl (sound.cat _) ((Free.refl _).mono_cat (.left ..))

abbrev flip (D : Type) (_ : Unit) := Equiv.prodComm D D


theorem fits {s δ H : ℝ} (hs : 1 ≤ s) (hc : log (Fintype.card D) = s^2)
    (hH : 0 ≤ H) (large : H ≤ s) (r : Routed D P C)
    (decay : ∀ a ∈ Set.Ioc (0 : ℝ) 1, 2*C*exp ((3-H-1/a)/C) ≤ δ^2*a^4) :
    Fits (land P) (leaf D) (bare F D) (flip D) (4*s) s H δ := by
  have sp : 0 < s := by linarith
  refine ⟨sp, hH, fun _ _ ↦ .inl rfl, sound, fun _ ↦ le_rfl, r.bare, fun a ha ↦ ?_⟩
  have rt : TestBound D P C (.ofEquiv (flip D ())) (s^2) := by
    rw [← hc]
    exact r.swap ((Equiv.punitProd D).symm : D ≃ Unit × D)
  let q := s * (1/a - 2)
  refine (upper d (t := s*H+q) rt hs (sound.cat _) ?free).trans ?end_
  case end_ =>
    have eqn : (s^2/s - (s*H+q)) / (C*s) = (3-H-1/a)/C := by
      dsimp [q]
      field_simp
      ring
    rw [eqn, mul_comm (2*C) s, mul_assoc s]
    exact mul_le_mul_of_nonneg_left (decay a ha) sp.le
  case free =>
    rw [test, gate_ofEquiv, extra, shift_cat, Tri.shift_shift, Tri.shift_shift]
    apply (Free.refl _).mono_cat
    apply Free.cat
    · refine Free.trans ((Free.refl _).mono_shift ?_) (.right ..)
      rw [hc, sq, mul_div_cancel_right₀ _ sp.ne']
      unfold q
      nlinarith
    · refine Free.trans ?_ (.left ..)
      rw [neg_add]
      exact (Free.of_orbit (fun _ ↦ .refl _)).shift _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout
