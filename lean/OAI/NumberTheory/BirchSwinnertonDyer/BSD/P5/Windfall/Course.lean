module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Collapse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Movie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft.Ready.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Settle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Arms

/-!
# The spare axes

Four spare axes split into two pairs. We can give each of the
two unary spares the one extra axis needed for recovery; all three
supports fit disjointly inside the original one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {I : Type} {C : Context} {B : AxBlock ℝ I}

namespace Roomy

theorem partition (r : Roomy C B 4) :
    ∃ Y Z, C.model.Trio B (C.model.block B.k) Y Z ∧ Roomy C Y 1 ∧ Roomy C Z 1 := by
  obtain ⟨k, hk⟩ := r.spare
  let a (i) := (k i).val
  have ainj : Function.Injective a := fun _ _ h => k.injective (Subtype.ext h)
  let M := C.model
  let Y (i j) : AxBlock ℝ Unit := {
    k := ⟨fun _ => a i, fun _ _ _ => Subsingleton.elim ..⟩
    s := M.pool (a i) ∪ M.pool (a j)
    mem := fun _ => Or.inl (M.mem_pool _) }
  have sub i j : (Y i j).s ⊆ B.s := Set.union_subset (hk i).2 (hk j).2
  have ok i j (h : i ≠ j) : Roomy C (Y i j) 1 := by
    refine ⟨⟨fun _ => (k _).property, fun _ _ hp => Or.inl hp⟩,
      ⟨⟨fun _ => k j, fun _ _ _ => Subsingleton.elim ..⟩, fun _ => ⟨?_, fun _ hp => Or.inr hp⟩⟩⟩
    rintro ⟨_, e⟩
    exact h (ainj e)
  have d0 i : Disjoint (M.block B.k).s (M.pool (a i)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨y, ⟨t, rfl⟩, h⟩ := M.mem_spread.mp hz
    have ne : B.k t ≠ a i := fun e => (hk i).1 ⟨_, e⟩
    exact Set.disjoint_left.mp (M.pool_disjoint (r.allows.mem t) (k i).property ne) h hz'
  have d i j : Disjoint (M.block B.k).s (Y i j).s :=
    Set.disjoint_union_right.mpr ⟨d0 i, d0 j⟩
  have p i j (h : i ≠ j) : Disjoint (M.pool (a i)) (M.pool (a j)) :=
    M.pool_disjoint (k i).property (k j).property (ainj.ne h)
  have hy := ok 0 1 (by decide)
  have hz := ok 2 3 (by decide)
  exact ⟨_, _,
    ⟨r.allows, M.allows_block r.allows.mem, hy.allows, hz.allows, r.allows.block_sub,
      sub .., sub .., d .., d .., Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr ⟨p _ _ (by decide), p _ _ (by decide)⟩,
         Set.disjoint_union_right.mpr ⟨p _ _ (by decide), p _ _ (by decide)⟩⟩⟩,
    hy, hz⟩

def left (r : Roomy C B 4) := r.partition.choose

def right (r : Roomy C B 4) := r.partition.choose_spec.choose

theorem pair (r : Roomy C B 4) :
    C.model.Trio B (C.model.block B.k) r.left r.right ∧
    Roomy C r.left 1 ∧ Roomy C r.right 1 :=
  r.partition.choose_spec.choose_spec

end Roomy

namespace Bill
variable {α β : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {x : I} {c : α → ℝ} {P : Primary}
  (u : Bill C P b B x c)

@[instance_reducible]
def job : Factor.Job C.R C.model.toModelPlan ⊤ b I (drape C.R) where
  light h := by cases h
  B := B
  A i := C.model.block (B i).k
  Y i := (u.room i).left
  Z i := (u.room i).right
  trio i := (u.room i).pair.1
  x := x
  O _ := 1
  ok := .one b u.allows
  c := c
  hc := u.base
  a := .plus P
  ha := C.model.mem_alphabet _
  g := gauge C P
  hg := (C.model.paysCost _).le.trans (cost_le_gauge ..)
  price := fee C P
  cost := gauge_lt_fee C P
  paidUp := cost_le_fee C P
  priced h := by cases h
  δ := 0
  sq := zero_mul _
  commute := by simp
  avail := by exact fun _ _ => WOp.Avail.coeff_zero
  offers h := by cases h

theorem pull_job (q : β → α) : (u.pull q).job = u.job.pull q := rfl

theorem job_margin_apply [DecidableEq I] (y : I) :
    u.job.margin y = if x = y then u.base.mult (fee C P) else 0 := by
  rw [u.job.margin_apply]
  have h : u.job.ok.margin = 0 := u.job.ok.valid.ctrl.tab_short _ fun _ => rfl
  rw [h, Pi.zero_apply, add_zero]
  rfl

theorem job_slate : Slate c (u.job.margin x) := by
  classical
  rw [job_margin_apply, ite_eq_left rfl]
  exact Slate.mult ..

theorem margin_eq (y : I) :
    u.margin y = Ctrl.reindex id b.linLe_loose.lin (u.job.margin y) := by
  classical
  rw [Draft.margin_apply, job_margin_apply]
  split <;> rfl

end Bill
end BSD.P5.Windfall
end

/-!
# Seeding a ticket on the spare

Use recovery to give a cleared reel at each prime-power
sensor. Divide through to get an ordinary reel at eventual primes,
using sharp-price continuation to prove admissibility.
-/

noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Seed

variable {X Y W Z : Seen R b B}

def Plays (x : Rig (saw R b B) X) (y : Rig (saw R b B) Y)
    (r : W ⟶ X) (a : W ⟶ Y) (e : W ⟶ Z) (t : X ⟶ Z) : Prop :=
  ∃ reel : X ⟶ W,
    (horizon R).Close (r ≫ reel) (𝟙 _) ∧
    (horizon R).Close (reel ≫ e) t ∧
    Scores x y (reel ≫ a)

def coef (s : Sonde R b B) (n : ℕ) : ℤ :=
  n.gcdA (s.p.val ^ s.n)

lemma undo (s : Sonde R b B) {n : ℕ} (pos : 0 < n) (small : n < s.p.val)
    {Q V : Obj s.sense.P} (f : Q ⟶ V) :
    coef s n • n • f = f := by
  let p := s.p.val
  let m : ℕ := p ^ s.n
  have cp : n.Coprime m :=
    (s.p.prop.coprime_iff_not_dvd.mpr fun h => small.not_ge (Nat.le_of_dvd pos h)).symm.pow_right _
  have h : coef s n * (n : ℤ) + n.gcdB m * m = 1 := by
    erw [mul_comm, mul_comm _ (m : ℤ), ← Nat.gcd_eq_gcd_ab n m, cp.gcd_eq_one]
    simp
  have := congrArg (· • f) h
  have killed : m • f = 0 := s.sense.charBoundObj.nsmul f
  simpa only [add_smul, mul_smul, natCast_zsmul, killed, smul_zero, add_zero, one_smul] using this

lemma play {x : Rig (saw R b B) X} {y : Rig (saw R b B) Y}
    (hx : x.Represented) (hy : y.Represented)
    {r : W ⟶ X} {a : W ⟶ Y} {e : W ⟶ Z} {t : X ⟶ Z}
    {n : Toll b.loose} (hn : Fare R n)
    (k : (seeLoose R b B).obj X ⟶ (seeLoose R b B).obj W)
    (ret : (seeLoose R b B).map r ≫ k = n.seen.app _)
    (short : k ≫ (seeLoose R b B).map e = n.seen.app _ ≫ (seeLoose R b B).map t)
    {f : (hear x).rep ⟶ (hear y).rep}
    (paid : (premium R b B x.rep).Paid (premium R b B y.rep) f)
    (long : (hear x).ap (hear y) f = k ≫ (seeLoose R b B).map a) :
    Plays x y r a e t := by
  let N i := (n.val i).toNat
  have pos i : 0 < N i := by unfold N; have := hn.pos i; omega
  have eff i : (N i : ℤ) = n.val i := Int.toNat_of_nonneg (hn.pos i).le
  have high i : ∀ᶠ p in (horizon R).through, N i < p.1.val := horizon_through R (N := _+1)
  let lose (s : Sonde R b B) := s.over b.loose B id
  let reel : X ⟶ W := fun s => coef s (N s.i) • k (lose s)
  refine ⟨reel, fun i => (high i).mono fun p h => ?_, fun i => (high i).mono fun p h => ?_,
    hx, hy, N, f, pos, hn.tame.congr (fun i => ?_), paid,
    long.symm ▸ (fun i => (high i).mono fun p h => ?_)⟩
  · let s : Sonde R b B := ⟨i, p.1, p.2⟩
    change r s ≫ (coef s (N i) • k (lose s)) = 𝟙 _
    have e : r s ≫ k (lose s) = n.val i • 𝟙 _ := congrFun ret (lose s)
    erw [Preadditive.comp_zsmul, e, ← eff, natCast_zsmul]
    exact undo s (pos _) h _
  · let s : Sonde R b B := ⟨i, p.1, p.2⟩
    have j : k (lose s) ≫ e s = (n.val i • 𝟙 _) ≫ t s := congrFun short (lose s)
    change (coef s (N i) • k (lose s)) ≫ e s = _
    erw [Preadditive.zsmul_comp, j, Preadditive.zsmul_comp, Category.id_comp, ← eff, natCast_zsmul]
    exact undo s (pos _) h _
  · rw [← eff, Int.cast_natCast]
  · let s : Sonde R b B := ⟨i, p.1, p.2⟩
    change k (lose s) ≫ a s = N i • ((coef s (N i) • k (lose s)) ≫ a s)
    erw [← Preadditive.nsmul_comp, smul_comm, undo s (pos i) h]

abbrev Deck (X : Seen R b B) := Rig (saw R b.loose B) ((seeLoose R b B).obj X)
abbrev Live := Ward (booth R b B)

lemma deck_eq (z p : Deck X) (q u : Deck Y)
    {i : z.rep ⟶ p.rep} {j : q.rep ⟶ u.rep}
    (hi : z.ap p i = 𝟙 _) (hj : q.ap u j = 𝟙 _) (k : p.rep ⟶ q.rep) :
    z.ap u (i ≫ k ≫ j) = p.ap q k := by
  rw [Rig.ap_comp _ p, Rig.ap_comp _ q, hi, hj, Category.id_comp, Category.comp_id]

lemma perform {x : Rig (saw R b B) X} {y : Rig (saw R b B) Y}
    (hx : x.Represented) (hy : y.Represented)
    {r : W ⟶ X} {a : W ⟶ Y} {e : W ⟶ Z} {t : X ⟶ Z}
    (w : Deck W) (p : Deck X) (q : Deck Y) (z : Deck Z)
    {post : w.rep ⟶ p.rep} {long : w.rep ⟶ q.rep}
    {short : w.rep ⟶ z.rep} {tear : p.rep ⟶ z.rep}
    (hr : w.ap p post = (seeLoose R b B).map r)
    (ha : w.ap q long = (seeLoose R b B).map a)
    (he : w.ap z short = (seeLoose R b B).map e)
    (ht : p.ap z tear = (seeLoose R b B).map t)
    {i : (hear x).rep ≅ p.rep} {j : (hear y).rep ≅ q.rep}
    (hi : (hear x).ap p i.hom = 𝟙 _) (hj : (hear y).ap q j.hom = 𝟙 _)
    {P : Live p.rep} {Q : Live q.rep}
    (high : (premium R b B x.rep).PIso P i)
    (high' : (premium R b B y.rep).PIso Q j)
    {n : Toll b.loose} (hn : Fare R n)
    (get : p.rep ⟶ w.rep)
    (ret : post ≫ get = n.center.onObj.app _)
    (pre : get ≫ short = n.center.onObj.app _ ≫ tear)
    (paid : P.Paid Q (get ≫ long)) :
    Plays x y r a e t := by
  have j' : q.ap (hear y) j.inv = 𝟙 _ := by
    erw [← Category.comp_id (q.ap _ _), ← hj, ← Rig.ap_comp, Iso.inv_hom_id, Rig.ap_id]
    exact hj.symm
  refine play hx hy hn (p.ap w get) ?_ ?_ (high.hom.comp (paid.comp high'.inv)) ?_
  · rw [← hr, ← Rig.ap_comp, ret, Rig.ap_toll]
  · rw [← he, ← ht, ← Rig.ap_comp, pre, Rig.ap_comp _ p, Rig.ap_toll]
  · rw [← ha, ← Rig.ap_comp]
    exact deck_eq _ p q _ hi j' _

end Seed
open Germ Seed

namespace Draft
variable {C : Context} {P : Primary} {c : α → ℝ} {B : α → AxBlock ℝ Unit}
variable (u : Draft C P b B () c)

abbrev printD (d : OTb b.loose Unit) := d.reindex id b.loose_lin

-- Large defeqs: pull the visible readings through the budget relaxation.
set_option maxHeartbeats 800000 in
lemma stage (p : Boot C.model.catalog b B u.word)
    (d : OTb b.loose Unit) {s m l}
    (sm : s ≤ m) (ml : m ≤ l) (ws : s.val ≤ d.width ())
    (k : u.Receipt d m) :
    Plays (p.rig (printD d) (atPaper m)) (p.rig (printD d) (atPaper l))
      (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _)
      (snip _ _ _ _ (s := atPaper s) sm) := by
  exact perform (p.represented ..) (p.represented ..)
    (u.wireRig d) (u.pinRig d m) (u.pinRig d l) (u.pinRig d s)
    (u.post_seen d m) (u.post_seen d l) (u.post_seen d s) (u.tear_seen d sm)
    (u.paper_pin_ap d m) (u.paper_pin_ap d l)
    (u.paper_pin_paid d m) (u.paper_pin_paid d l)
    k.fare k.get k.ret (k.pre s sm ws) (k.paid l ml)

open P3.Odd in
lemma level {v : α → ℝ} (h : Ctrl v ℝ) : Uniform (iheft () h) := by
  intro i
  refine ⟨0, -h i, ?_⟩
  have e : (0 : Backdrop).pole = 0 := Pole.uniform_zero
  simp [iheft, iunary, Twist.rectangle, Backdrop.atDepth, e]
  rfl

variable (room : ∀ i, Roomy C (B i) 1)
include room

lemma on_range (p : Boot C.model.catalog b B u.word)
    {h : Ctrl b.loose.u ℝ} {s m l}
    (r : Range (-gauge C P) (gauge C P) c h s m l) :
    Plays (p.rig (printD (iheft () h)) (atPaper m))
      (p.rig (printD (iheft () h)) (atPaper l))
      (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _)
      (snip _ _ _ _ (s := atPaper s) r.sm) := by
  let d := iheft () h
  have w : d.width () = h := by simp [d, iheft_eq]
  have large : u.charge ≤ h := fun i => r.lower_symm i
  have nn := u.charge_nonneg.trans large
  have wide : d.WideWith u.valid.margin := by
    unfold Twist.WideWith
    rw [show (Set.univ : Set Unit) = {()} by ext ⟨⟩; simp, Twist.bigOn_singleton, w]
    have tab : u.valid.margin () = _ := WrdCtrl.tab_ins C.model.cost u.hc (.plus P) () ()
    rw [tab, ite_eq_left rfl]
    exact (u.hc.mult.monotone' (cost_le_gauge ..)).trans large
  have ready : u.Ready d m :=
    ⟨room, level h, (C.model.frame u.valid).toInertia.inZero wide, w.trans_ge nn,
      by rw [w]; exact fun i => r.detect i⟩
  have q : Subquad b.loose.u (u.ratio d) := by
    obtain ⟨J, k⟩ := r.upper
    refine (Subquad.const _ J).of_le fun i => ?_
    rw [ratio, w, abs_of_nonneg (div_nonneg (nn i) (Real.exp_pos _).le)]
    exact ((div_le_iff₀ (Real.exp_pos _)).mpr (k i)).trans (le_abs_self _)
  have t : s.val ≤ d.width () := by
    rw [w]
    exact fun i => (r.short i).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gauge_pos ..).le) (Real.exp_pos _).le))
  exact stage u p d r.sm r.ml t (ready.receipt q).some

lemma play (p : Boot C.model.catalog b B u.word)
    {h : Ctrl b.u ℝ} {s m l}
    (r : Range (-gauge C P) (gauge C P) c h s m l) :
    Plays (p.rig (iheft () h) m) (p.rig (iheft () h) l)
      (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _) (Germ.read _ _ _ _ _)
      (snip _ _ _ _ r.sm) :=
  let e := b.linLe_loose
  have k : Range (-gauge C P) (gauge C P) c (Ctrl.reindex id e.lin h)
      (durPull id e s) (durPull id e m) (durPull id e l) :=
    ⟨r.sm, r.ml, r.short, r.detect, r.bound⟩
  u.on_range room p k

end Draft

theorem Bill.backing {C : Context} {P : Primary} {c : α → ℝ} {x : I}
    (u : Bill C P b B x c) :
    u.job.Backing C.model.catalog := by
  intro A ha p h s m l r
  have room : ∀ i, Roomy C (A i) 1 := by
    rcases ha with rfl | rfl
    · exact fun i => (u.room i.1).pair.2.1
    · exact fun i => (u.room i.1).pair.2.2
  have v : Draft C P b.bump A () u.job.bump.c :=
    ⟨u.low, fun i => (room i).allows, u.job.bump.hc.mono b.bump.linLe_loose.lin⟩
  obtain ⟨reel, hret, hshort, hcan⟩ := v.play room p r
  refine ⟨⟨r.sm, r.ml, reel, ?_, hret, hshort, hcan⟩⟩
  rw [show u.job.bump.baton = 0 from rfl]
  unfold Baton.onWire Baton.onPin
  rw [Baton.zero_arrow, Baton.zero_arrow]
  exact Limits.comp_zero.trans Limits.zero_comp.symm

end BSD.P5.Windfall
end

/-!
# Applying the arm construction
-/

public section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

theorem Bill.course {α I : Type} [Finite I] [LinearOrder I]
    {C : Context} {b : Budget α} {B : α → AxBlock ℝ I}
    {x : I} {c : α → ℝ} {P : Primary}
    (u : Bill C P b B x c) :
    u.job.Course C.model.catalog := by
  exact ⟨u.job_slate, fun q L => Factor.throughArms _ (u.pull q).job (u.pull q).backing L⟩

end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
