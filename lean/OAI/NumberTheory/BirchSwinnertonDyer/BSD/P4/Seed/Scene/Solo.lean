module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Holster

/-!
# Lifting on a half-band

Works through the first n digits on the window block. The same
low-cost word works for **all** sufficiently fine samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Preadditive Log P2 P3 Filter Sample Holster

variable {R : Realization} {p : Nat.Primes}
variable (s : Scene R p) (i : Bool)

def weight (m : ℕ) := p.val ^ (2*s.n-m)
abbrev M := s.weight 0

lemma M_pos : (0:ℝ) < s.M := by
  exact_mod_cast pow_pos p.prop.pos (2*s.n-0)

lemma scales {m} (h : m ≤ 2*s.n) : (s.weight m : ℝ) * p.val^m = s.M := by
  simp [M,weight,← pow_add,Nat.sub_add_cancel h]

lemma climbs {m} (h : m < 2*s.n) : s.weight (m+1) * p.val = s.weight m := by
  rw [weight,weight,← pow_succ]
  congr 1
  omega


abbrev Row := Fin (s.M+1)

def mark (j : s.Row) := s.start - j.val * s.L / s.M

lemma first : s.mark 0 = s.start := by simp [mark]
lemma last : s.mark (Fin.last _) = s.start - s.L := by
  rw [mark,Fin.val_last,mul_div_cancel_left₀ _ s.M_pos.ne']

lemma pay_weight {j k : s.Row} {m} (h : m ≤ 2*s.n)
    (e : j.val + s.weight m = k.val) :
    s.cost m ≤ s.mark j - s.mark k := by
  rw [mark,mark,← e,Nat.cast_add,s.cost_eq]

  refine le_of_eq ?_
  have : s.L / p.val^m = s.weight m * s.L / s.M := by
    rw [div_eq_div_iff (pow_ne_zero _ (positive p).ne') s.M_pos.ne',← s.scales h]
    ring
  rw [this]
  ring


variable [R.World]

abbrev T := s.w.twig
abbrev forest := s.T.grove s.n
abbrev high (j : s.Row) := s.mark j + s.w.d

abbrev pocket (j : s.Row) := s.w.win (s.mark j)
abbrev leaf (j : s.Row) := s.forest.B (s.mark j) (s.high j)

abbrev board := Table.raw s.pocket
abbrev eye := R.eye p s.n
abbrev screen : Table (fun j => s.forest.B (s.mark j) (s.high j)) :=
  s.board.map s.eye

abbrev ring := s.eye.mapEndRingHom s.board.box


structure Seat where
  mask (j) : s.pocket j ⟶ s.pocket j
  eye_mask (j) : s.eye.map (mask j) = s.w.helm s.n (s.mark j) (coin (half p i))


variable (m : ℕ)

abbrev trueForm (q : Sample p) (f : PlaceForm p) (n) :=
  s.T.flint n (half p i) q (s.part m) f

abbrev chip (q : Sample p) (f : PlaceForm p) (j k) : s.leaf j ⟶ s.leaf k :=
  strike (s.trueForm i m q f s.n) _ _ _ _

lemma acts_chip (q f) (h : m ≤ 2*s.n) {j k} (e : j.val + s.weight m = k.val) :
    Acts (s.trueForm i m q f s.n) (s.chip i m q f j k) :=
  let u := (le_blaze ..).trans (s.pay_weight h e)
  (s.T.loss_flint ..).acts u (by rwa [high,high,add_sub_add_right_eq_sub])


def disc (q f) := s.screen.roll (s.weight m) (s.chip i m q f)

lemma shows_disc (q f) (h : m ≤ 2*s.n) :
    Shows s.screen (s.weight m) (s.trueForm i m q f s.n) (s.disc i m q f) :=
  .roll (fun _ _ => s.acts_chip i m q f h)

lemma disc_pow (q f d) (h : m < 2*s.n) :
    s.disc i (m+1) q (root f d (m+1)) ^ p.val = s.disc i m q (root f d m) := by
  refine ((s.shows_disc i (m+1) q (root f d (m+1)) h).pow p.val).unique ?_
  rw [s.climbs h,trueForm,part,Twig.flint_pow]
  exact s.shows_disc i m q (root f d m) h.le


variable {m}

abbrev falseForm (l : s.Label m) (n) :=
  s.T.sap n (coin (half p i)) * s.T.sweep n (s.op i l) (s.pay i m)

namespace Seat
variable {s i} (a : s.Seat i)

def toy (l : s.Label m) (j k) :=
  s.w.run (s.mark j) (s.mark k) (s.op i l) ≫ a.mask k

def lift (l : s.Label m) := s.board.roll (s.weight m) (a.toy l)

/-- Only need lifts through the planned depth 2n. -/
def alphabet : Set (End s.board.box) :=
  {x | x = -1 ∨ ∃ m ≤ 2*s.n, ∃ l : s.Label m, x = a.lift l}

lemma toy_scan (l : s.Label m) (j k) :
    s.eye.map (a.toy l j k) =
      s.w.scan s.n (s.mark j) (s.mark k) (s.op i l) ≫
        s.w.helm s.n (s.mark k) (coin (half p i)) := by
  rw [toy,Functor.map_comp,a.eye_mask]

lemma screen_lift (l : s.Label m) :
    s.ring (a.lift l) =
      s.screen.roll (s.weight m) (fun j k => s.eye.map (a.toy l j k)) :=
  s.board.map_roll (s.weight m) (a.toy l) s.eye

lemma shows_lift (l : s.Label m) (h : m ≤ 2*s.n) :
    Shows s.screen (s.weight m) (s.falseForm i l s.n) (s.ring (a.lift l)) := by
  rw [a.screen_lift]
  refine .roll fun j k e => ?_
  rw [a.toy_scan]
  exact (s.T.acts_sap s.n s.w.h _ _).mul (s.T.acts_sweep_w s.n s.w.h _ _ (s.pay_weight h e))

lemma comm (q f) (l : s.Label m) (h : m ≤ 2*s.n) :
    Commute (s.disc i m q f) (s.ring (a.lift l)) :=
  ((a.shows_lift l h).commute (s.shows_disc i m q f h)
    (s.T.flint_through _ _ _ _ _ (fun b =>
      (s.T.commute_sap s.n _ b).mul_left
        (s.T.comm s.n _ _ b)))).symm


lemma vanish {f} {l : s.Label m} (h : m ≤ 2*s.n) (g : Height.Fits l f) :
    ∀ᶠ q in fine p, Van (p.val^1) (s.disc i m q f - s.ring (a.lift l)) := by
  have shed :
      s.falseForm i l s.n ≫ s.T.shed s.hn =
        s.T.shed s.hn ≫ s.falseForm i l 1 := by
    rw [falseForm,falseForm,End.mul_def,End.mul_def,assoc,s.T.shed_sap,
      ← assoc,s.T.shed_sweep,assoc]
  filter_upwards [g.chime (half p i)] with q ch
  rw [disc,a.screen_lift]
  refine s.screen.van_roll _ _ _ fun j k e => ?_
  have pay := s.pay_weight h e
  let r n := s.w.scan n (s.mark j) (s.mark k) (s.op i l) ≫
    s.w.helm n (s.mark k) (coin (half p i))
  have truth : Acts (s.trueForm i m q f 1)
      (show (s.T.grove 1).B (s.mark j) (s.high j) ⟶
       (s.T.grove 1).B (s.mark k) (s.high k) from r 1) :=
    s.T.hear_through (q.coal_hot _) (s.pay i m) (s.fee_nonneg i m) (le_blaze ..)
      (s.plays i l) (s.on i) ch s.w.h (s.large m) pay
  have lies n := (s.T.acts_sap n s.w.h (s.mark k) (coin (half p i))).mul
    (s.T.acts_sweep_w n s.w.h (s.op i l) (s.pay i m) pay)
  rw [a.toy_scan,Van.iff_reduction (eyeRed R p s.hn (s.pocket k)),
    sub_comp,sub_eq_zero]
  trans s.T.daub s.hn (s.mark j) (s.high j) ≫ r 1
  · refine ((s.acts_chip i m q f h e).comp (s.T.acts_shed s.hn _ _)).unique ?_
    rw [trueForm,Twig.flint,s.T.shed_frac (q.coal_hot _)]
    exact (s.T.acts_shed s.hn _ _).comp truth
  · symm
    refine ((lies _).comp (s.T.acts_shed s.hn _ _)).unique ?_
    rw [shed]
    exact (s.T.acts_shed s.hn _ _).comp (lies 1)

end Seat


lemma kill : p.val ^ s.n • 𝟙 s.screen.box = 0 :=
  eyeKill R p s.n s.board.box

def words := s.n * p.val + RootLifts.bound p.val s.n + s.n

namespace Seat

variable {s i} (a : s.Seat i)

theorem solve (f) :
    ∃ y, Cost a.alphabet y s.words ∧
      ∀ᶠ q in fine p, s.ring y = ∑ d ∈ Finset.range s.n,
        (p.val ^ d : ℕ) • s.disc i 0 q (root f d 0) := by
  choose l ok using fun d m => Height.fits s.k (s.part m) (root f d m)
  let x d m := a.lift (l d m)
  let F := Van.fil p.val s.n s.kill
  let U := {q | ∀ d < s.n, ∀ m ≤ 2*s.n,
    s.disc i m q (root f d m) - s.ring (x d m) ∈ F.small 1}
  have hu : ∀ᶠ q in fine p, q ∈ U :=
    (eventually_all_finite (Set.finite_Iio _)).mpr fun d _ =>
      (eventually_all_finite (Set.finite_Iic _)).mpr fun m h =>
        a.vanish h (ok d m)

  let π := RingHom.pi (fun _ : U => s.ring)
  let chip d m (q : U) := s.disc i m q (root f d m)
  have systems d (hd : d < s.n) :
      ∃ T : RootLifts π (F.replicate U) p.val a.alphabet, T.digit 0 = chip d 0 := by
    refine ⟨⟨chip d, fun m h => funext fun q => s.disc_pow i m q f d h, x d,
      fun m h => .inr ⟨m,h,_,rfl⟩, fun m h q => q.prop d hd m h,
      fun m h => funext fun q => a.comm q (root f d m) (l d m) h,
      ?_, .inl rfl⟩,rfl⟩
    intro q
    rw [Pi.natCast_apply]
    exact Van.cast_small _ _ s.kill

  obtain ⟨y,e,c⟩ := RootLifts.lift_sum _ systems
  refine ⟨y,c,?_⟩
  filter_upwards [hu] with q h
  have := congrFun e ⟨q,h⟩
  rw [Finset.sum_apply] at this
  exact this

end Seat


abbrev heel : s.Row := Fin.last _

def strip (y : End s.board.box) := s.board.put 0 ≫ y ≫ s.board.out s.heel

def Hit (K : Skin p) (f : PlaceForm p) (z : s.pocket 0 ⟶ s.pocket s.heel) : Prop :=
  ∀ᶠ q in fine p, Acts (s.T.flint s.n K q s.r f)
    (show s.forest.B (s.mark 0) (s.high 0) ⟶
      s.forest.B (s.mark s.heel) (s.high s.heel) from s.eye.map z)


theorem Seat.solo (a : s.Seat i) (f) :
    ∃ y, Cost a.alphabet y s.words ∧ s.Hit (half p i) f (s.strip y) := by
  obtain ⟨y,c,h⟩ := a.solve f
  refine ⟨y,c,?_⟩
  filter_upwards [h] with q eq
  have d : (0 : s.Row).val + s.weight 0 = s.heel.val := zero_add _
  rw [strip,Functor.map_comp,Functor.map_comp]
  change Acts _ (s.screen.put 0 ≫ s.ring y ≫ s.screen.out s.heel)
  let read : End s.screen.box →+ (s.leaf 0 ⟶ s.leaf s.heel) :=
    { toFun := fun x => s.screen.put 0 ≫ x ≫ s.screen.out s.heel
      map_zero' := by erw [Limits.zero_comp,Limits.comp_zero]
      map_add' := by intros; erw [add_comp,comp_add] }
  change Acts _ (read _)
  rw [eq,s.T.flint_digits,map_sum]
  refine Acts.sum (X := s.forest) (Y := s.forest) _ fun j _ => ?_
  rw [map_nsmul]
  apply Acts.nsmul
  change Acts _ (s.screen.put 0 ≫ _ ≫ s.screen.out s.heel)
  rw [disc,s.screen.read _ _ d]
  have a := s.acts_chip i 0 q (root f j 0) (by omega) d
  rw [trueForm,s.part_zero] at a
  exact a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene
