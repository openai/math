module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Deal
public import OAI.NumberTheory.Langlands.Jump
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Dynamo
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Cost of a convoy

Bound displacement globally. At the central price also bound
the mass ratio; this costs room for the truck motions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Lab Cube

namespace Fleet

variable {n : ℕ} {ι : Type} {L : Lab ι} {U V : Venue L}
    {x : Vtx n → ι → ℝ} {f : Footage (Vtx n) U.C V.C}

def toll (n d : ℕ) : ℝ :=
  4*d + ∑ i : (Die.weight n).idx, |((Die.weight n).shift i : ℝ)|

def load (n d : ℕ) (r : ℝ) : ℝ :=
  Fintype.card (Die.weight n).idx * Real.exp (4*d*r)

private lemma pays (d) (i : (Die.weight n).idx) :
    4*d + |((Die.weight n).shift i : ℝ)| ≤ toll n d := by
  unfold toll
  gcongr
  exact Finset.single_le_sum (f := fun j => |((Die.weight n).shift j : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma readout {C D : DGCat.{0}} [Stable D]
    (f : Footage (Vtx n) C D) (X : C.Obj) :
    Exact (f.h ⋙ (vert (K := C.bar) D X).h) :=
  fun _ _ _ _ _ t => (vert (K := C.bar) D X).exact (f.exact t)

variable [Price.InitialAPI] {d : ℕ}
    (b : V.P.Bench d)
include b

lemma shift (c : Fleet U V x f) {z w} (hz : z ∈ L.tube) (hw : w ∈ L.tube) :
    (U.P.price z).Sends (V.P.price w) (f.ob (Die.weight n)).h (toll n d) := by
  constructor
  · intro p X h
    refine (V.P.price w).ge_tw (readout f X) (Die.weight n) (fun i q l => ?_)
    apply ((c ((Die.weight n).cell i).obj).sends b hz hw).ge h
    linarith [pays d i, neg_le_abs (((Die.weight n).shift i : ℝ))]
  · intro p X h
    refine (V.P.price w).low_tw (readout f X) (Die.weight n) (fun i =>
      (V.P.price w).low_mono (((c ((Die.weight n).cell i).obj).sends b hz hw).low h) ?_)
    linarith [pays d i, le_abs_self (((Die.weight n).shift i : ℝ))]

lemma mass (c : Fleet U V x f) {z} (hz : z ∈ L.tube) {r : ℝ} (hr : 0 < r)
    (fit : ∀ s, L.Fits (x s) (r • im z)) (X) :
    (V.P.price z).mass ((f.ob (Die.weight n)).ob X) ≤
      load n d r * (U.P.price z).mass X := by
  refine ((V.P.price z).mass_tw (readout f X) (Die.weight n)).trans ?_
  rw [load, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    ((c ((Die.weight n).cell i).obj).loaded b hz hr (fit _)).2 X

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Cost on a ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG _root_.Filter LatticeModifications Lab Cube UpperHalfPlane

variable {n : ℕ} {ι : Type} {L : Lab ι} {U V : Venue L}
    {x : Vtx n → ι → ℝ} {f : Footage (Vtx n) U.C V.C}
    {H : ι → ℝ}

def noon (u : ℝ) := swell u (center 0)

lemma noon_coe (u) : (noon u : ℂ) = ↑(max 1 u) * Complex.I := by
  change _ • _ = _
  rw [Complex.real_smul]
  have : (center 0 : ℂ) = Complex.I := by apply Complex.ext <;> simp [center]
  rw [this]

lemma im_dir (H : ι → ℝ) (z : ℍ) :
    Lab.im ((z : ℂ) • rc H) = z.im • H := by
  funext i; change (_ * (H i : ℂ)).im = _ * _
  simp

lemma wet_ray (p : L.Pos H) (z : ℍ) :
    (z : ℂ) • rc H ∈ L.tube :=
  mem_tube.mpr (by rw [im_dir]; exact p.smul z.im_pos)

lemma noon_cont (e : Equipped U) (p : L.Pos H) :
    Continuous (fun u => ascend U H (noon u)) := by
  let := e.desk.finite
  apply e.desk.bench.cont.comp_continuous _ (fun _ => wet_ray p _)
  simp only [noon_coe]
  fun_prop

lemma Fleet.cost [Price.InitialAPI] (c : Fleet U V x f) (e : Equipped V)
    (p : L.Pos H) :
    ∃ k : ℝ, ∀ u, 1 ≤ u → k ≤ u → ∀ z : ℍ,
      (ascend U H (noon u)).Sends (ascend V H z) (f.ob (Die.weight n)).h k ∧
      ∀ X, (ascend V H (noon u)).mass ((f.ob (Die.weight n)).ob X) ≤
        k * (ascend U H (noon u)).mass X := by
  have hx (s) : ∀ᶠ u : ℝ in atTop, L.Fits (x s) (u • H) := by
    obtain ⟨l,_,w⟩ := p.exists_fits (x s)
    exact (eventually_ge_atTop l).mono fun _ t => w.mono (p.nn.le_smul t)
  obtain ⟨l,w⟩ := eventually_atTop.mp (eventually_all.mpr hx)
  obtain ⟨d,b⟩ := e.desk.bound
  refine ⟨max (max (toll n d) (load n d 1)) l,fun u hu t z =>
    ⟨(c.shift b (wet_ray p _) (wet_ray p _)).mono
      ((le_max_left _ _).trans (le_max_left _ _)),fun X => ?_⟩⟩
  refine (c.mass b (wet_ray p _) zero_lt_one ?_ X).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      ((ascend U H (noon u)).mass_nonneg X))
  intro s
  rw [one_smul,im_dir,noon,swell_height hu]
  exact w _ ((le_max_right _ _).trans t) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Refunding and sensing are enough
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

open Sweep Probe UpperHalfPlane

abbrev sky (d : Day S x) (p) := ascend (d.site p) d.hd

namespace Festival

variable (t : d.Festival p q K)

abbrev src := d.face p t.a
abbrev tgt := d.face q t.b

abbrev early := ascend t.src d.hd
abbrev late := ascend t.tgt d.hd

abbrev due := d.issue p t.s

lemma display_l (z : ℍ) :
    (d.sky p z).Display (t.early z) t.L.h :=
  ticket_truck t.lhs.ticket (wet_ray t.twin.lhs.hd z)

lemma display (z : ℍ) :
    (d.sky q z).Display (t.late z) t.R.h :=
  ticket_truck t.rhs.ticket (wet_ray t.twin.rhs.hd z)

private lemma lit {M} (m : 0 < M)
    (l : Lit (fun u => d.sky p (noon u)) t.g t.α t.w t.due 0.435 M) :
    t.goal := by
  refine ⟨M,m,?_⟩
  intro j hj u hu v
  have z : d.sky p (noon u) = d.ray p ((u : ℂ) * Complex.I) :=
    congrArg (d.ray p) (by rw [noon_coe, max_eq_right hu])
  dsimp only
  rw [← z]
  exact l j hj u hu v

/-- Read the clip's wage in mass after the deferred jump. -/
def Refund (W : Enh t.src.C t.tgt.C) :=
  ∃ r : ℝ, ∀ᶠ u in Filter.atTop, ∀ p₀ X,
    (d.sky p (noon u)).Ioc (p₀-0.066) (p₀+0.066) X →
    ‖t.due X‖ ≤ r * (t.late (noon u)).mass (W.ob (t.L.obj X))

variable {t} {J : Enh (d.C p) (d.C q)}

lemma defect {W} (k : Tied t.α t.β t.L.rep t.R.rep J W) (h : t.Refund W) :
    ∃ r : ℝ, ∀ u, r ≤ u → ∀ p₀ X,
      (d.sky p (noon u)).Ioc (p₀-0.066) (p₀+0.066) X →
      ‖t.due X‖ ≤ r * (d.sky q (noon u)).mass (J.ob X) := by
  obtain ⟨r,c⟩ := h
  obtain ⟨l,w⟩ := Filter.eventually_atTop.mp c
  refine ⟨max l r,fun u hu p₀ X x => ?_⟩
  have eq : (t.late (noon u)).mass (W.ob (t.L.obj X)) =
      (d.sky q (noon u)).mass (J.ob X) :=
    ((t.late _).mass_iso (k.1.some.app X).symm).trans ((t.display _).mass _)
  have y := w _ ((le_max_left _ _).trans hu) p₀ X x
  rw [eq] at y
  exact y.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Price.mass_nonneg ..))

variable (t) [PricingAPI]

/-- Sensing via fresh probe readings. -/
def Heard (J : Enh (d.C p) (d.C q)) :=
  ∃ (N : DGCat.{0}) (_ : Stable N) (v : Drum N) (_ : v.P.IsIntegral)
    (m : ℕ) (l : ℝ), ∀ u : ℚ, 1 ≤ u → l ≤ u →
    ∃ (good : ℚ → (d.C q).Obj → Prop) (G : t.tgt.C.Obj ⥤ (axle m N).Obj),
      (∀ z, (t.late (swell u z)).Display (v.sound m z) G) ∧
      (∀ x (a : ℚ), x + l < a → Generates (d.sky q (swell u (center x))) (good a)) ∧
      ∀ a, ∀ e : TriCat.Exact ((t.R.h ⋙ G) ⋙ tap m N a),
        (shutter t.β _ e).Fresh (C := (d.C p).triCat) v.P (good a) J.h

/-- Given a bare jump intertwined with W, hear it. -/
def Audible (W : Enh t.src.C t.tgt.C) :=
  ∀ J, Tied t.α t.β t.L.rep t.R.rep J W → t.Heard J

variable [FundingAPI] [FadeAPI] [Price.InitialAPI] [DayLaw] [SealLaw]
    {n : ℕ} {x₀ : Vtx n → d.F → ℝ} {f : Footage (Vtx n) (d.C p) (d.C q)}

theorem collect (s : Shine) {W : Enh t.src.C t.tgt.C}
    (c : Fleet (d.site p) (d.site q) x₀ f)
    (k : Tied t.α t.β t.L.rep t.R.rep (f.ob (Die.weight n)) W)
    (h : t.Refund W) (e : t.Audible W) :
    t.goal := by
  have pos := t.twin.lhs.hd
  obtain ⟨_,_,v,i,m,l,hear⟩ := e _ k
  obtain ⟨j,cost⟩ := c.cost t.twin.rhs.site pos
  obtain ⟨r,z⟩ := defect k h
  have dyn : Dynamo (d.sky p) (d.sky q) t.late t.α t.β (f.ob (Die.weight n)).h
      t.R.h t.due m v := {
    cont := (noon_cont t.twin.lhs.site pos).continuousOn
    exact := (f.ob _).exact
    display := t.display
    bridge := k.2
    cost := ⟨j,fun u hu g _ => cost u hu g _⟩
    defect := ⟨r,fun u _ => z u⟩
    integral := i
    sense := ⟨l,hear⟩ }
  obtain ⟨_,b,y⟩ := dyn.lit s t.left t.right
  exact lit t b y

variable [Shuttle.TicketLaw] [CastLaw] [RoofLaw] [CoinLaw] [MintLaw]
    [Teller.DepositLaw] [Teller.AngleLaw] [BookLaw]
    {w : Col → ℚ} {m : d.Q.Yaw} (v : d.Vessel p q n w m)
    {k : Spar (d.ed q)} {e : ℚ} {p₀ : 0 ≤ e}
    {u : d.viewPan p q n}
    {h : Footage (Vtx n) t.src.C t.tgt.C}

/-- Cubic jump criterion. -/
theorem deliver (s : Shine) (cs : d.Slim p) (ds : d.Slim q)
    (pr : v.Screen k u p₀) (l : k.fee e = m) (tour : ReelTour u x₀ h)
    (b : t.Refund (h.ob (Die.weight n)))
    (a : t.Audible (h.ob (Die.weight n))) :
    t.goal := by
  obtain ⟨_,good,k⟩ := t.deal v cs ds pr l tour
  exact t.collect s good (k _) b a

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
