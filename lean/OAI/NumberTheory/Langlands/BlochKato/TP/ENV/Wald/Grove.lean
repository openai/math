module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Verdure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Whorl

/-!
# Detecting shade of ordinary entry on one spot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

open ArithmeticGeometry.Langlands


open Studio Local CMP Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B}
  (p : ℕ) [Fact p.Prime]

lemma orbit_pin (σ : AbsGal ℚ) :
    (Face.orbit p σ).toPin = σ • basePt (vee p) := by
  apply PinPoint.ext
  ext x
  rw [PinPoint.abv_smul,basePt_abv]
  let f := pClosure _ _ (resChar_rat p)
  have hi := f.isometry_bar (isometry_pClosure _ _ _).continuous
  change ‖(Local.base p).bar (σ⁻¹ x)‖ = ‖(rat p).loc.bar (σ⁻¹ x)‖
  rw [← base_square p (resChar_rat p)]
  exact (hi.norm_map_of_map_zero (map_zero f.bar) _).symm

variable {p}

lemma spot_checkers (U : Spot p) : Checkers (vee p) U.zone U.pin := by
  intro x
  by_cases h : x ∈ U.zone
  · rw [ite_eq_left ⟨Spot.rational_zone h,h⟩,Spot.pin_on h]
  · rw [ite_eq_right (fun i => h i.2),Spot.pin_off h]

variable {x : ℕ} {k : Set (Paint K)} {d : Paint K}
  {F : Fabric R (Paint K)} {c : Lit p F (tick K p x)}

lemma cone_zero (pl : c.Placed) (U : Spot p) (z)
    (h : (c.capOne k d U.sector.ind).f z = 0)
    (w : ℝ) (nw : 0 ≤ w) :
    ∃ q : F.To (panes [tick K p x] k w) d
      (insert (tack K x ((w * (tuner p).gain) • U.pin)) k) d,
      q.map.f ((F.capEval _ _ _ w nw).f z) = 0 := by
  have q : F.To (panes [tick K p x] k w) d (insert (U.stepper (tack K x) w) k) d :=
    F.insertTo k (map_nonneg (tick K p x) nw) (map_nonneg _ nw) le_rfl
      (sub_le_sub_left (Spot.stepper_mono le_top _ nw) d)
  refine ⟨q,?_⟩
  have i := (F.seen_insert (K := k) (d := d) (U.stepper (tack K x)) nw)
  have a : F.Seen (tick K p x) (panes [tick K p x] k w) d := F.seen_insert _ nw
  have e : q.map.f ((c.act a U.sector.ind).f ((F.capEval _ _ _ w nw).f z)) = 0 := by
    have t := c.capOne_eval k d w nw U.sector.ind z
    rw [h,map_zero] at t
    exact (congrArg q.map.f t.symm).trans (map_zero _)
  rw [c.natural a i.timer le_rfl q,pl _ i] at e
  exact e

variable {M : Coef} {c : Lit p (S.F M) (tick K p x)}
  (g : A.Illustrated)

lemma leaf_shade (pl : c.Placed) {X : Test} (h : Bower A X x k) (l : Growth x d)
    (b : Labels) (U : Spot p) (onU : Face.orbit p (b x) ∈ U)
    (z) (hz : (c.capOne k d U.sector.ind).f z.val = 0) :
    leaf g.toBilled p M h l z ∈ B.shade _ _ _ b := by
  obtain ⟨rfl,rfl⟩ := show Bower A X x k from h
  have n := h.line p l
  let t := ordinary g.toBilled M X h.cut
  obtain ⟨y,rfl⟩ := (t.knot_bij n).surjective z
  rw [leaf,t.enter_knot n]
  refine (g.dark M X _ (spot_checkers U) _).mp ?_ b (by rwa [← orbit_pin,Spot.mem_zone])
  rw [Port.dark,Submodule.mem_iInf]
  intro s
  obtain ⟨w,nw,le⟩ : ∃ w : ℝ, 0 ≤ w ∧ s ≤ l.t (vee p) + w * (tuner p).gain :=
    ⟨max _ 0,le_max_right _ _, sub_le_iff_le_add'.mp
      ((div_le_iff₀ n.pos).mp (le_max_left _ _))⟩
  obtain ⟨q,eq⟩ := cone_zero pl U _ hz w nw
  exact t.port.bay_anti _ _ le
    ((Port.knot_bay t.read n (g.tight M X) (spot_checkers U) y w nw q).mp eq)

/-- To detect shade on an edge, it's enough to see vanishing of an
appropriate piece of the spot-projection. -/
lemma leaf_spot (pl : c.Placed)
    {X : Fan} (h : Bower A X.test x k)
    {y E} (hy : X.leaves = {y}) (he : turn ((X.win y).run K) = E)
    (l : Growth x d) (b : Labels) (U : Spot p) (onU : Face.orbit p (b x) ∈ U)
    (F : GField)
    (q : (S.F M).CapTo [tick K p x] k d [tick K p x]
      {seam x y (E.piece F (F.proj (b x * (b y)⁻¹)))} d)
    (z) (hz : q.map.f ((c.capOne k d U.sector.ind).f z.val) = 0) :
    leaf g.toBilled p M h l z ∈ B.shade _ _ _ b := by
  apply g.reflect (whorl_le X b F) rfl _ _ (whorl_contains X b F)
  have w : Bower A (whorl X b F) x {seam x y (E.piece F (F.proj (b x * (b y)⁻¹)))} :=
    ⟨h.root, by rw [g.cut,whorl_cut hy,he,show X.root = x from h.root]⟩
  rw [← leaf_plain _ _ _ w l _ _ _ q]
  apply leaf_shade g pl w l b U onU
  have n j : (S.F M).CapSeen (tick K p x) [tick K p x] j d :=
    (S.F M).capSeen_of_mem (List.mem_cons_self ..)
  exact (c.cap_nat (n _) (n _) q _ _).symm.trans hz

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
