module
public import OAI.NumberTheory.EllipticRank.Gate.Song.Track
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Pair

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}

/-- Missing a core costs its capacity. Add a fresh core signal; from
the sum hear the core contribution, so both signals. -/
lemma edge {x : t.Ω r → t.R} {k j : Sector (Housing.Axis t.d)}
    (m : j ≤ k) (ty : Typed k x) (dark : Black (proj j x))
    (l : F.τ.Live F.deck x) :
    F.τ.H F.deck x + t.cap r j ≤ t.cap r k := by
  obtain ⟨w,n⟩ := Seat.exists_fresh (sectorStation t.C t.frame j t.R) F.τ.roots
  have h : Typed j w.sym := (fresh_hue _ _ _ _).seat w
  have cost : OpenAir (t.space r) (sectorStation t.C t.frame j t.R) (t.cap r j) := by
    rw [Stage.cap,div_eq_mul_inv,← t.DZ]
    exact .sector ..
  rw [← cost.rate,← H_fresh w F.good n l]
  have y := ty.add (h.mono m)
  have g := w.add_good F.good n 0
  let L := l.enlarge_left {w.root} (tap w.sym)
  let M : (F.τ.enlarge {w.root}).Live (F.deck+tap w.sym) w.sym := .le Test.snd_le
  have S : (F.τ.enlarge {w.root}).Live (F.deck+tap w.sym) (x+w.sym) := L.map₂ M (·+·)
  refine le_trans ?_ ((cheap_cap y).H g S)
  rw [← add_zero ((F.τ.enlarge _).H _ (x+w.sym))]
  refine g.H_compare (L.pair M) S (.up (may ?_) Test.snd_le)

  intro R; simp only [tap,Realm.has_tap]; intro u
  have e : Agree (proj j (x+w.sym)) w.sym :=
    (proj_add _ ty.color h.color).trans (by simpa using (agree_zero.mpr dark).add (proj_of_typed h))
  have p := e.holds (proj_holds _ y.color u)
  exact (by simpa using u.sub p : R.Held x 1).pair p

namespace Track
variable {a : Shape (t.g r)}

abbrev ear (x : F.Track a) (i) := t.ear a i x.sig

/-- Black on core projections. -/
def Dark (x : F.Track a) : Prop :=
  ∀ i, Black (proj (t.focus a i) (x.ear i))

lemma edge_cap {x : F.Track a} (h : x.Dark) : x.H ≤ t.s^3 * a.vol := by
  let := Fintype.ofFinite (t.Wire a)
  refine (F.good.H_mono (x.live.map (t.see a)) (fun _ _ h => (t.see a).injective h)).trans ?_
  refine (F.good.H_pi (live_ear x.live)).trans ?_
  rw [← t.caps a,finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have e := edge (t.trim_le ..) (x.tune i) (h i) (live_ear x.live i)
  have j : (1-t.s^3)*t.cap r (t.air a i) ≤ t.cap r (t.focus a i) := by
    rw [Stage.cap,Stage.cap,← mul_div_assoc,← mul_assoc,t.log_ring]
    have := t.E_pos r
    gcongr
    exact t.trim_mass ..
  change _ + t.cap r (t.focus a i) ≤ _ at e
  linarith only [e,j]

/-- Typed on cores. -/
def Center (x : F.Track a) : Prop :=
  ∀ i, Typed (t.focus a i) (x.ear i)

lemma crop (x : F.Track a) : ∃ y, y.Center ∧ (x-y).H ≤ t.s^3 * a.vol := by
  let z u := (t.see a).symm (fun i => proj (t.focus a i) (x.ear i) u)
  have e (i) : t.ear a i z = proj (t.focus a i) (x.ear i) := by
    funext; simp [Theater.ear,z]
  have h (i) : Typed (t.focus a i) (t.ear a i z) := by
    rw [e]; exact proj_typed _ (x.tune.color i)
  have j : F.τ.Live F.deck z := ear_live fun i => by
    rw [e]; exact proj_live _ (x.tune.color i) (live_ear x.live i)
  let y : F.Track a := ⟨z,fun i => (h i).mono (t.trim_le ..),j⟩
  refine ⟨y,h,edge_cap fun i => ?_⟩
  change Black (proj _ (t.ear a i (x.sig-z)))
  rw [ear_sub]
  refine agree_zero.mp ((proj_sub _ (x.tune.color i) (h i).color).trans ?_)
  rw [← e]
  exact agree_zero.mpr (proj_of_typed (h i)).symm

lemma crop_compare {x y : F.Track a}
    (h : ∀ i, Agree (proj (t.focus a i) (x.ear i)) (proj (t.focus a i) (y.ear i))) :
    (x-y).H ≤ t.s^3 * a.vol := by
  refine edge_cap fun i => ?_
  change Black (proj _ (t.ear a i (x.sig-y.sig)))
  rw [ear_sub]
  exact (proj_sub _ (x.tune.color i) (y.tune.color i)).symm.black (h i)

/-- Distance distortion upper surcharge. -/
def Loss {b : Shape (t.g r)} (f : F.Track a → F.Track b) (d : ℝ) :=
  ∀ x y, (f x - f y).H ≤ (x-y).H + d

lemma Loss.comp {b c : Shape (t.g r)} {f : F.Track a → F.Track b}
    {g : F.Track b → F.Track c} {d e} (h : Loss g e) (i : Loss f d) :
    Loss (fun x => g (f x)) (d+e) :=
  fun x y => by rw [← add_assoc]; exact (h _ _).trans (add_le_add (i x y) le_rfl)

/-- Upgrade crossing on cores (inputs and projected outputs) to
arbitrary tracks, paying entropy fees. -/
lemma crop_cross {f g : F.Track a → F.Track a} {d e}
    (h : Loss f d) (j : Loss g e)
    (eq : ∀ x, x.Center → ∀ i,
      Agree (proj (t.focus a i) ((f x).ear i)) (proj (t.focus a i) ((g x).ear i))) (x) :
    (f x-g x).H ≤ 3*(t.s^3 * a.vol) + d + e := by
  obtain ⟨y,c,m⟩ := crop x
  linarith only [crop_compare (eq y c),m,
    dist_triangle (f x) (f y) (g x), dist_triangle (f y) (g y) (g x),
    dist_symm y x, h x y, j y x]
