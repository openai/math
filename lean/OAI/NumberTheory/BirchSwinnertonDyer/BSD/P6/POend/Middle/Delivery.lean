module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Inscription
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Frame

/-!
# Delivery: from comparison to inscription

Uses the adèlic comparison output `CanCompare` and the existence of
frames, plus our geometry claim `Printing`. Prescribing packet tests
and comparing readings is exactly what we need to compare middle
scores; here we work out the transport under change of basis and the
effect of the turns.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
open _root_.Matrix Matrix _root_.Filter Filter
open Ad Door Cal Macro Press Rank Common.TruncPath

/-- Monodromy powers preserve stillness. -/
private lemma still_zpow {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : Split ι) {G : Type} [Group G] (f : G →* Matrix ι ι ℤ_[2])
    (x : G) (h : t.Still (f x)) (j : ℤ) :
    t.Still (f (x ^ j)) := by
  cases j with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    exact h.pow j
  | negSucc j =>
    have e (y) : f y⁻¹ = (f y)⁻¹ := by
      symm
      apply inv_eq_left_inv
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [zpow_negSucc, e]
    apply Split.Still.inv _ ((Group.isUnit _).map f)
    rw [map_pow]
    exact h.pow _


variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (d : Batch L t a) (b : Rotor d.I) (s : Split d.I)
    {U : OpenSubgroup L.G}

private lemma still_turn (h : s.Still (loopZ d b)) (j : ℤ) :
    s.Still (b.spin ℤ_[2] (monodromy d (fun _ => t.turn ^ j))) := by
  have hm := h.map (Int.castRingHom ℤ_[2])
  rw [loopZ,b.spin_map] at hm
  exact still_zpow s ((b.spin ℤ_[2]).toMonoidHom.comp (monodromy d))
    (fun _ => t.turn) hm j

private lemma near (u : Rigid d b s U) {w : ℕ} {x y : U}
    (h : NearGal d w y x) :
    Near (middleRep d b s U u) w y x := by
  intro i j
  let f := PadicInt.toZModPow w (p := 2)
  have k :
      f.mapMatrix (rep d b ((y : L.G)⁻¹)) =
      f.mapMatrix (rep d b ((x : L.G)⁻¹)) := by
    show f.mapMatrix (b.spin ℤ_[2] (d.gal _)) = f.mapMatrix (b.spin ℤ_[2] (d.gal _))
    rw [b.spin_map,b.spin_map,h.inv]
  have e := congrArg (fun M => M (i : d.I) j) k
  rw [← Nat.cast_ofNat (R := ℤ_[2]), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact e


private def oldTest (w : ℕ) (H : Cell s.V) : AddSubgroup (Mail w d.I) :=
  (pack s w H).map (send w (b.read ℤ_[2]))

private lemma transport
    (h : s.Still (loopZ d b)) (u : Rigid d b s U)
    (T : Tile) (j : ℤ) (g : U) (H : Cell s.V) :
    ((oldTest d b s T.B.width H).map (move d T j g)).map
        (send _ (b.write ℤ_[2])) =
      pack s T.B.width (H.map (label (middleRep d b s U u) g)) := by
  let M := moveMatrix d j g
  let F := b.spin ℤ_[2] M
  let G := b.spin ℤ_[2] M⁻¹
  let ρ := middleRep d b s U u
  have fg : F * G = 1 := by
    unfold F G
    rw [← map_mul,mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp
      (moveMatrix_unit ..)),map_one]
  have gf : G * F = 1 := by
    unfold F G
    rw [← map_mul,nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp
      (moveMatrix_unit ..)),map_one]

  have hf : s.Stable F ∧ s.mid F = ρ g := by
    have k := still_turn d b s h j
    have q : s.Stable (b.spin ℤ_[2] (d.gal g)) := u g
    unfold F M moveMatrix
    rw [map_mul, k.toStable.mid_mul q,k.mid,one_mul]
    exact ⟨k.toStable.mul q,rfl⟩
  have hg : s.Stable G := by
    rw [← inv_eq_left_inv gf]
    exact hf.1.inv ((moveMatrix_unit ..).map (b.spin ℤ_[2]))

  have em : s.mid G = ρ g⁻¹ := by
    calc
      _ = s.mid G * (ρ g * ρ g⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← mul_assoc, ← hf.2, ← hg.mid_mul hf.1,gf,Split.mid_one,one_mul]

  change (((pack s _ H).map (send _ (b.read ℤ_[2]))).map (send _ M⁻¹)).map _ = _
  rw [AddSubgroup.map_map, AddSubgroup.map_map]
  rw [← send_mul, ← send_mul, ← mul_assoc]
  change (pack s _ H).map (send _ G) = _
  rw [send_pack s _ hg hf.1 gf fg,em]
  rfl

variable (q : d.J → Quill)

private def tiles (ℓ r : ℕ) (s : Schedule) (n : ℕ) : Tile := ⟨ℓ,r,s.m n⟩

private def request (T : ℕ → Tile) (H : ℕ → Cell s.V) : Cal.Test d T :=
  fun n => oldTest d b s (T n).B.width (H n)

/-- The reading corresponding to a packed test. -/
private lemma readPacked
    (h : s.Still (loopZ d b)) (u : Rigid d b s U)
    (p : Press) (W : p.Board)
    (τ : ℕ → ℂ) (j : ℕ → ℤ) (g : ℕ → U)
    (H : ℕ → Cell s.V) :
    imprint d q (tiles p.ℓ p.r p.s) W τ j (fun n => g n) (request d b s _ H) =
    bite (plate W d.w (fun n => b.read ℂ * d.frame q (τ n)))
      (p.packed s (shift (middleRep d b s U u) g H)) := by
  let T := tiles p.ℓ p.r p.s
  let f := fun n => d.frame q (τ n)
  let Z := plate W d.w f
  let k : ℕ → Matrix d.I d.I ℂ := fun _ => b.read ℂ
  let req : p.Test (d.I × Fin 2) :=
    fun i => moved d T j (fun n => g n) (request d b s T H) i.1
  let v : Wire (p.Letters (d.I × Fin 2)) (p.Letters (d.I × Fin 2)) :=
    fun i => send (p.depth i.1) (b.write ℤ_[2])
  change bite Z req = bite (plate W d.w (k * f)) _

  have iso : (banded Z).Iso v (banded (plate W d.w (k * f))) := by
    have eb := inv_eq_left_inv (b.write_read ℤ_[2])
    unfold v
    rw [← eb, ← banded_congr (full_turn_plate W d.w
      (Eventually.of_forall fun n => d.unit_frame q (τ n))
      (Eventually.of_forall fun _ => b.isUnit_read ℂ))]
    exact iso_turn Z b.inv ⟨⟨_,_,b.inv_mat,b.mat_inv⟩,rfl⟩

  have test : p.packed s (shift (middleRep d b s U u) g H) = req.map v :=
    funext fun i => (transport d b s h u (T i.1) (j i.1) (g i.1) (H i.1)).symm

  rw [test]
  exact iso.rank _ _ _

private lemma phase (s : Schedule) (w : Window) {ℓ r : ℕ} (τ : ℕ → ℂ)
    (h : ∀ n, IsPhase (tiles ℓ r s n) w.c w.β (τ n)) :
    s.Climbs w τ := by
  refine Eventually.of_forall fun n => ?_
  have e : (τ n).im = s.height w n := by
    simp [(h n).im,Tile.k,tiles,Schedule.height, Schedule.p, Schedule.k]
  rw [e, abs_of_nonneg (h n).re.1]
  exact ⟨le_rfl, by linarith [s.height_pos w n], (h n).re.2.trans (by norm_num)⟩

/-- Geometry in single packets plus comparison gives inscription. -/
public theorem deliver (hp : Printing) : Inscription := by
  intro L t a d b s q h
  obtain ⟨U₀,hU₀⟩ := canCompare d q
  refine ⟨U₀, ?_⟩
  intro U hU u

  obtain ⟨N,hN,hw⟩ : ∃ N : ℤ, 1 ≤ N ∧ ∀ i, d.w i ∈ Set.Icc (-N) N := by
    obtain ⟨N,hN⟩ := (Set.finite_range (fun i => |d.w i|)).bddAbove
    exact ⟨_,le_max_left 1 N,fun i =>
      abs_le.mp ((hN (Set.mem_range_self i)).trans (le_max_right ..))⟩
  obtain ⟨C,hC,frame⟩ := exists_frame N hN

  refine ⟨postmark N C, ?_⟩
  intro m sh v H ℓ r growth left right
  change H + resolution N ≤ ℓ at left
  change H + resolution N ≤ r at right
  obtain ⟨ξ,pos,win⟩ := hU₀ U hU N hN hw C hC ℓ r
    (by omega) (by omega) v.c v.β v.cpos ⟨v.pos,v.le⟩
  refine ⟨mark m ξ, ξ, ratio_mark _ pos.le,pos,?_⟩
  intro I J _ _ _ x K

  let cell : Option J → ℕ → Cell s.V
    | none => ⊥
    | some j => K j
  let T := tiles ℓ r m
  let req := fun j => request d b s T (cell j)
  obtain ⟨air,g,hnear,wins⟩ := win m.u m.m m.large x req
  let p (i : I) : Press := ⟨m,air i,ℓ,r⟩
  choose W f using fun i => frame (p i).e
    (dial_dy m.u m.m m.large (air i) m.even)
  obtain ⟨τ,j,tau,eq⟩ := wins W fun i => ⟨(f i).grid,(f i).marker⟩

  have climbs i := phase m v (τ i) (tau i)
  let mat i := fun n => b.read ℂ * d.frame q (τ i n)
  have fit i : Fit N C (W i) d.w (mat i) H := {
    toFrame := f i
    weights := hw
    unit := Eventually.of_forall fun n => (b.isUnit_read ℂ).mul (d.unit_frame q _)
    growth := growth (τ i) (climbs i)
    left := left
    right := right
  }
  have printed i := hp (fit i) s sh

  let Z i := plate (W i) d.w (mat i)
  let ρ := middleRep d b s U u
  refine ⟨g, fun i => score s (Z i),
    fun i => Eventually.of_forall fun n => near d b s u (hnear i n),
    fun i => (printed i).1,
    fun i => ⟨τ i,climbs i,(printed i).2⟩, ?_⟩

  intro i k t
  let signal i l := (bite (Z i) ((p i).packed s (shift ρ (g i) (cell l)))).real
  have same l : signal i l = signal k l :=
    congrArg Dim.real <|
      (readPacked d b s q h u (p i) (W i) (τ i) (j i) (g i) (cell l)).symm.trans
        ((eq i k l).trans (readPacked d b s q h u (p k) (W k) (τ k) (j k) (g k) (cell l)))
  have base i : (bite (Z i) ((p i).packed s ⊥)).real = signal i none := by
    unfold signal
    rw [show shift ρ (g i) (cell none) = ⊥ from funext fun _ => Submodule.map_bot _]
  exact congrArg₂ (fun x y : ℝ => (x - y) / 2) (same (some t))
    ((base i).trans ((same none).trans (base k).symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
