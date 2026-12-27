module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### A stage: block hardware and plan

A stage (`Hard`, `Plan`) is an intermediate expression
between the original product of workers and the final contraction of
descriptor tensor with product of block kernels. As well as the types
and invariants we prove some consequences:
* magnitude/mass bookkeeping;
* exact Easy closure at terminal heights from the tag estimate;
* initial stage directly from tagged worker.

For the approximation invariant see `Reached` and `iterate` in `Finish.lean`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

@[expose] public noncomputable section

/-! ### Easy/Reads conveniences -/

section
variable {I α β : Type} [Fintype I] [View α] [View β]
variable {c d m : ℕ} {x : α → ℚ}

lemma easy_congr (h : Easy c x) {y} (e : ∀ a, x a = y a) : Easy c y := funext e ▸ h

lemma int_easy (h : Easy c x) (a) : IntVal (x a) :=
  let ⟨z,e⟩ := h.integral a; ⟨z,e.symm⟩

lemma easy_pi {x : I → α → ℚ} (h : ∀ i, Easy c (x i)) :
    Easy (Fintype.card I*c) (fun a : I → α => ∏ i, x i (a i)) := by
  simpa using Easy.pi h

lemma join_runs [Fintype α] [Fintype β] {y : β → ℚ} {u : α → β}
    (h : Easy c x) (k : Easy d y) (w : Runs m u) :
    Easy (c+m+d) (fun a => x a * y (u a)) := by
  classical
  have p : Runs m (fun a => (a,u a)) := Reads.both w
  refine easy_congr ((h.map_runs p).join k Wired.id.snd).sum_right ?_
  intro a
  simp [ite_and]

end

/-! ### Tapes -/

variable {s : Size} {i : ℕ}

abbrev Size.Tape (s : Size) (i : ℕ) := TagTape (s.g i) (s.v i)
abbrev Size.Flag (s : Size) (i : ℕ) := FlagTape (s.g i) (s.v i)

lemma Size.tag_box (s : Size) (i : ℕ) : Box (4 * s.R i) (s.Tape i) := by
  refine (((Box.fin _).fun_type _).prod
    (((Box.bitVec _).fun_type _).prod ((Box.bitVec _).fun_type _))).mono ?_
  rw [Fintype.card_fin]
  unfold R
  trop [s.g_le_v i]

def eff (t : s.Flag i) : s.Tape i := if t.1 then t.2 else TagTape.idle _ _

lemma eff_wt (t : s.Flag i) : (eff t).wt = t.wt := by
  rcases t with ⟨_|_,t⟩ <;> simp [eff, TagTape.wt, TagTape.valid_idle, FlagTape.wt, FlagTape.Valid]

lemma runs_eff (s : Size) (i : ℕ) : Runs (3 * (4 * s.R i)) (eff (s:=s) (i:=i)) := by
  have r := (Honors.ite (x := Prod.snd) (y := fun _ => TagTape.idle _ _)
    Prod.fst ((s.tag_box i).thin.fits _)).reads
  exact ((Reads.wired id (.pair Wired.id.fst (.pair Wired.id.snd (.const _)))).trans r).mono
    (by simp)

lemma flag_dig (t : s.Flag i) : Dig t.wt := by unfold FlagTape.wt; split <;> simp

lemma Size.flag_box (s : Size) (i : ℕ) : Box (8 * s.R i) (s.Flag i) :=
  (Box.bool.prod (s.tag_box i)).mono (by trop [(s.dyrVol i).pos])

/-! ### Stage -/

structure Port (s : Size) where
  Slot : Type
  A : Type
  [fS : Fintype Slot]
  [eS : DecidableEq Slot]
  [fA : Fintype A]
  [vA : View A]
  card : Fintype.card Slot = s.P

attribute [instance] Port.fS Port.eS Port.fA Port.vA

abbrev Port.W (p : Port s) := Rail s.k p.Slot × p.A

def Port.deal (p : Port s) (v : Fin s.T → p.A) (r : Rail s.k (Fin s.T × p.Slot))
    (i : Fin s.T) : p.W :=
  (pullRail (Prod.mk i) r,v i)

/-- Block hardware. -/
structure Hard (p : Port s) (i : ℕ) where
  J : Type
  O : Type
  Call : Type
  [fJ : Fintype J]
  [fO : Fintype O]
  [fC : Fintype Call]
  [eJ : DecidableEq J]
  [eC : DecidableEq Call]
  [vO : View O]
  ker : (O × (J → p.W)) × (Call → s.Flag i) → ℚ
  card : Fintype.card J = s.j i
  thin : Thin ((s.j i)^2 * s.T^4) O
  physical : Fintype.card Call * s.R i ≤ s.B^100 * s.w i
  easy : Easy (s.n^2000 * s.w i) ker
  mag (x) : PowBd ((s.B^300 * s.w i : ℕ) : ℤ) (ker x)

attribute [instance] Hard.fJ Hard.fO Hard.fC Hard.eJ Hard.eC Hard.vO

variable {p : Port s}

/-- Path space and planner. -/
structure Plan (h : Hard p i) where
  Path : Type
  [fY : Fintype Path]
  [vY : View Path]
  act : Path → Bool
  exp : Path → ℤ
  opt : Path → s.Blk i → h.O
  atW : Path → s.Blk i → h.J → Fin s.T
  mass : Path → s.Blk i → ℕ
  box : Box ((i+1)*s.T^500) Path
  run : Runs ((i+1)*s.T^500) (fun y =>
    (act y, exp y, fun b => (mass y b,opt y b,atW y b)))
  perm (y) : Function.Bijective (Function.uncurry (atW y))
  bound (y) : (exp y).natAbs ≤ s.n * s.W i
  cap (y b) : mass y b ≤ Fintype.card h.Call
  supports (y b w t) :
    h.ker ((opt y b,w),t) ≠ 0 → FlagTape.enabled t ≤ mass y b
  load (y) : act y → 4 * (∑ b, mass y b) * s.R i ≤ s.W i

attribute [instance] Plan.fY Plan.vY

namespace Hard
variable (h : Hard p i)

abbrev Socket := h.O × (h.J → p.W)
abbrev Calls := h.Call → s.Flag i

def closed (x : h.Socket) : ℚ := ∑ t : h.Calls, h.ker (x,t) * ∏ c, (t c).wt

lemma closed_int (x) : IntVal (h.closed x) :=
  .sum fun t => (int_easy h.easy _).mul (.prod fun c => (flag_dig (t c)).intVal)

lemma calls_box : Box (Fintype.card h.Call * (8 * s.R i)) h.Calls :=
  (s.flag_box i).fun_type _

lemma closed_mag (x) : PowBd ((s.B^301 * s.w i : ℕ) : ℤ) (h.closed x) := by
  refine (PowBd.sum h.calls_box.thin.card fun t =>
    (h.mag (x,t)).mul (Dig.powBd (.prod fun c => flag_dig (t c)))).mono ?_
  trop [h.physical,s.basic]

/-- Terminal closure, given the exact terminal tag estimate. -/
lemma easy_closed (short : s.g i ≤ s.n^3)
    (tag : Easy (s.n * s.R i * s.g i) (fun t : s.Tape i => t.wt)) :
    Easy (s.n^2001 * s.w i) h.closed := by
  have flag : Easy (s.n^8 * s.R i) (fun t : s.Flag i => t.wt) := by
    refine easy_congr ((join_runs (s.flag_box i).easy tag (runs_eff s i)).mono ?_)
      (by simp [eff_wt])
    trop [s.nbig]
  exact ((h.easy.join (easy_pi fun _ => flag) Wired.id.snd).sum_right).mono
    (by trop [s.basic,h.physical])

end Hard

namespace Plan
variable {h : Hard p i} (q : Plan h)

abbrev socket (y : q.Path) (w : Fin s.T → p.W) (b : s.Blk i) : h.Socket :=
  (q.opt y b,fun j => w (q.atW y b j))

def blocks (y : q.Path) (w : Fin s.T → p.W) : ℚ :=
  ∏ b, h.closed (q.socket y w b)

def term (y : q.Path) (w : Fin s.T → p.W) : ℚ :=
  if q.act y then 2^q.exp y * q.blocks y w else 0

def val (w : Fin s.T → p.W) : ℚ := ∑ y, q.term y w

lemma blocks_int (y w) : IntVal (q.blocks y w) := .prod fun _ => h.closed_int _

lemma blocks_mag (hi : s.OK i) (y w) :
    PowBd ((s.B^301 * s.W i : ℕ) : ℤ) (q.blocks y w) := by
  refine (PowBd.prod fun b => h.closed_mag (q.socket y w b)).mono ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card_Blk]
  trop [hi.total]

lemma path_count (hi : s.OK i) : Fintype.card q.Path ≤ 2^(s.T^502) :=
  q.box.thin.card.trans (Nat.pow_le_pow_right (by decide) (by trop [hi.bound,s.basic]))

lemma mass_bound (y b) : q.mass y b * s.R i ≤ s.B^100 * s.w i :=
  (Nat.mul_le_mul_right _ (q.cap y b)).trans h.physical

lemma mass_bits (hi : s.OK i) (y b) : q.mass y b < 2^s.T := by
  trop [s.basic,s.highT,hi.vol,q.mass_bound y b]

end Plan

lemma enabled_le {I : Type} [Fintype I] (t : I → s.Flag i) :
    FlagTape.enabled t ≤ Fintype.card I := by
  unfold FlagTape.enabled
  exact (Finset.sum_le_sum (g := fun _ => 1) fun j _ => by cases (t j).1 <;> decide).trans (by simp)

/-- The worker is already a single-worker block, with trivial planner. -/
lemma start (x : p.W → ℚ)
    (hx : Tagged (s.g 0) (s.v 0) (s.w 0) x) :
    ∃ h : Hard p 0, ∃ q : Plan h, ∀ w, q.val w = ∏ k, x (w k) := by
  obtain ⟨y,ey,ex⟩ := hx
  let ker (z : (Unit × (Unit → p.W)) × (Unit → s.Flag 0)) :=
    y (z.1.2 (), (z.2 ()).2) * if true = (z.2 ()).1 then 1 else 0
  have ek : Easy (s.w 0) ker := by
    exact (ey.tensor (Easy.point true)).pull
      (u := fun z : (Unit × (Unit → p.W)) × (Unit → s.Flag 0) => ((z.1.2 (), (z.2 ()).2), (z.2 ()).1))
      (v := fun z => (((),fun _ => z.1.1),fun _ => (z.2,z.1.2)))
      (.pair (.pair (Wired.id.fst.snd.app ()) (Wired.id.snd.app ()).snd)
        (Wired.id.snd.app ()).fst)
      (.pair (.pair (.const ()) (.pi fun _ => Wired.id.fst.fst))
        (.pi fun _ => .pair Wired.id.snd Wired.id.fst.snd))
      (fun _ => rfl)
  let h : Hard p 0 := {
    J := Unit
    O := Unit
    Call := Unit
    ker := ker
    card := by simp [Size.j]
    thin := Thin.unit.mono (Nat.zero_le _)
    physical := by
      rw [Fintype.card_unit]
      trop [s.R_load 0,s.basic]
    easy := ek.mono (by trop [s.basic])
    mag z := by
      have : PowBd (s.w 0) (ker z) := by simpa [PowBd] using ek.abs_le z
      exact this.mono (by trop [s.basic])
  }
  let e : s.Blk 0 ≃ Fin s.T := finCongr (by simp [Size.r,Size.j])
  let q : Plan h := {
    Path := Unit
    act := fun _ => true
    exp := fun _ => 0
    opt := fun _ _ => ()
    atW := fun _ b _ => e b
    mass := fun _ _ => 1
    box := Box.unit.mono (Nat.zero_le _)
    run := (Reads.const _ _).mono (Nat.zero_le _)
    perm _ := ((Equiv.prodPUnit _).trans e).bijective
    bound _ := Nat.zero_le _
    cap _ _ := by simp [h]
    supports _ _ _ t _ := (enabled_le t).trans (by simp [h])
    load _ _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, s.card_Blk]
      trop [s.ok_zero.vol]
  }
  refine ⟨h,q, fun w => ?_⟩
  have eq (z : Unit × (Unit → p.W)) : h.closed z = x (z.2 ()) := by
    change ∑ t : Unit → s.Flag 0, ker (z,t) * ∏ c, (t c).wt = _
    rw [← (Equiv.funUnique _ _).symm.sum_comp, ex, Fintype.sum_prod_type]
    simp [ker,FlagTape.wt,FlagTape.Valid]
  rw [← e.prod_comp]
  change ∑ y : Unit, q.term y w = _
  rw [Fintype.sum_unique]
  change (2 : ℚ)^(0 : ℤ) * (∏ b, h.closed (q.socket () w b)) = _
  rw [zpow_zero,one_mul]
  exact Finset.prod_congr rfl fun b _ => eq _

/-! ### Planner operations on the new reports -/

lemma fin_box {n w : ℕ} (h : n < 2^w) :
    Box (w + 64*(w+1)) (Fin (n+1)) := by
  let a := Fin (2^w)
  let e : {x : a // x.val ≤ n} ≃ Fin (n+1) :=
    ⟨fun x => ⟨x.val.val,Nat.lt_succ_of_le x.property⟩,
     fun y => ⟨⟨y.val,y.isLt.trans_le h⟩,Nat.le_of_lt_succ y.isLt⟩,
     fun _ => rfl, fun _ => rfl⟩
  have w0 : Wired (fun x : {x : a // x.val ≤ n} => x.val) :=
    Wired.comap _ Subtype.val_injective
  have we : Wired e := .of_finVal (by
    change Wired (fun x : {x : a // x.val ≤ n} => x.val.val)
    exact .comp .finVal w0)
  have r : Runs (64*(w+1)) (fun x : a => decide (x.val ≤ n)) := by
    exact ((Reads.wired id (.pair .finVal (.const n))).trans
      (Honors.nat_le (fun x => x.isLt) (fun _ => h)).reads).mono (by simp)
  exact ⟨(Thin.fin h).mono (Nat.le_add_right _ _),
         ((Box.fin w).easy.restrict_runs r).reindex e we⟩

namespace Size
variable (s i)

abbrev Report := s.Cell i → (s.cfg i).Msg

def Light (r : s.Report i) : Prop :=
  4 * (∑ c, (r c).enabled) * s.R (i+1) ≤ s.Z * s.W i

def InClip (z : ℤ) : Prop := z.natAbs ≤ s.B^500 * s.W i

instance (r : s.Report i) : Decidable (s.Light i r) := by unfold Light; infer_instance
instance (z : ℤ) : Decidable (s.InClip i z) := by unfold InClip; infer_instance

def expStep (z : ℤ) (r : s.Report i) : ℤ := z + ∑ c, (r c).exponent

variable {s i}

lemma Going.msg_box (h : s.Going i) : Box (s.T^2) (s.cfg i).Msg := by
  have f := fin_box h.report_space
  refine (f.prod (f.prod (f.prod (f.fun_type _)))).mono ?_
  rw [show Fintype.card Layer.Four = 4 by decide]
  trop [s.Tbig]

lemma Going.report_box (h : s.Going i) : Box (s.T^3) (s.Report i) :=
  (h.msg_box.fun_type _).mono (by trop [h.cells_small])

lemma Going.exp_bound (h : s.Going i) {z : ℤ} (hz : z.natAbs ≤ s.n*s.W i) (r : s.Report i) :
    (s.expStep i z r).natAbs ≤ s.n * s.W (i+1) := by
  have one (c) : |(r c).exponent| ≤ ((s.n * (s.cfg i).w : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (r c).exponent_le
  have many : (∑ c, (r c).exponent).natAbs ≤ s.n * s.W i := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun c _ => one c)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card_Cell]
    trop [h.w_total]
  exact (Int.natAbs_add_le ..).trans (by trop [s.basic,s.W_next i])

end Size

namespace Plan
variable {h : Hard p i} (q : Plan h)

def Use (y : q.Path) : Prop := q.act y ∧ s.InClip i (q.exp y)

instance (y : q.Path) : Decidable (q.Use y) := by unfold Use; infer_instance

lemma through_clip (hi : s.OK i) (y : q.Path) (w : Fin s.T → p.W) (z : ℚ)
    (hz : q.act y → Through ((s.B^600 * s.W i : ℕ) : ℤ) (q.blocks y w) z) :
    Through s.prec (q.term y w) (if q.Use y then 2^(q.exp y) * z else 0) := by
  by_cases hy : q.act y; swap
  · simp [hy,Use,term]
  simp only [Use,hy,true_and,term,ite_true,Size.InClip,
    ← Int.ofNat_le,Int.natCast_natAbs]
  refine Through.clip ?_ (q.blocks_int y w) ((q.blocks_mag hi y w).mono ?_)
    (fun _ => (hz hy).mono ?_)
  · trop [s.basic,hi.prec_le]
  · rw [le_sub_iff_add_le]
    trop [s.basic,hi.prec_le]
  · trop [s.basic,hi.prec_le]

end Plan
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
