module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rotation


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
open P3 Common.Hodge Disk

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {s t u : Type*} {R S : Type*} [CommRing R] [CommRing S]

def batch (f : X →+ Y) : (s → X) →+ (s → Y) :=
  { toFun := fun x i => f (x i)
    map_zero' := funext fun _ => map_zero f
    map_add' := fun _ _ => funext fun _ => map_add f _ _ }

lemma batch_inj {f : X →+ Y} (h : Function.Injective f) :
    Function.Injective (batch (s := s) f) :=
  fun _ _ e => funext fun _ => h (congrFun e _)

lemma batch_eq {f g : X →+ Y} (e : ∀ x, f x = g x) (x : s → X) :
    batch f x = batch g x :=
  funext fun _ => e _

-- Use only as a function; arrays as ordinary Pi types.
abbrev Engine (R X : Type*) [CommRing R] [AddCommGroup X] :=
  R →+* AddMonoid.End X

abbrev piece (a : Engine R X) (d : R) := batch (s := s) (a d)

lemma piece_mul (a : Engine R X) (d d' : R) (x : s → X) :
    piece a (d * d') x = piece a d (piece a d' x) := by
  unfold piece; rw [map_mul]; rfl

lemma piece_one (a : Engine R X) (x : s → X) :
    piece a 1 x = x := by
  unfold piece; rw [map_one]; rfl

lemma piece_sum (a : Engine R X) (d : t → R) (x : s → X) (b) :
    piece a (∑ i ∈ b, d i) x = ∑ i ∈ b, piece a (d i) x := by
  unfold piece; rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  exact AddMonoidHom.finsetSum_apply _ _ (x j)

lemma batch_piece {a : Engine R X} {b : Engine S Y} {f : X →+ Y} {d : R} {e : S}
    (h : ∀ x, f (a d x) = b e (f x)) (x : s → X) :
    batch f (piece a d x) = piece b e (batch f x) :=
  funext fun _ => h _

section
variable [Fintype t]

def drive (a : Engine R X) (M : Matrix s t R) : (t → X) →+ (s → X) :=
  { toFun := fun x i => ∑ j, a (M i j) (x j)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [Finset.sum_add_distrib] }

lemma drive_apply (a : Engine R X) (M : Matrix s t R) (x : t → X) (i) :
    drive a M x i = ∑ j, a (M i j) (x j) := rfl

lemma batch_drive {a : Engine R X} {b : Engine S Y} {f : X →+ Y}
    {M : Matrix s t R} {N : Matrix s t S}
    (h : ∀ i j x, f (a (M i j) x) = b (N i j) (f x)) (x : t → X) :
    batch f (drive a M x) = drive b N (batch f x) := by
  funext i
  change f (drive a M x i) = _
  simp only [drive_apply,map_sum,h]
  rfl

lemma piece_drive (a : Engine R X) (d : R) (M : Matrix s t R) (x : t → X) :
    piece a d (drive a M x) = drive a M (piece a d x) :=
  batch_drive (fun i j z =>
    DFunLike.congr_fun (show a d * a (M i j) = a (M i j) * a d by
      rw [← map_mul, ← map_mul, mul_comm]) z) _

lemma drive_one [DecidableEq t] (a : Engine R X) (x : t → X) :
    drive a (1 : Matrix t t R) x = x := by
  funext i
  rw [drive_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.one_apply_eq,map_one]; rfl
  · intro j _ h
    rw [Matrix.one_apply_ne h.symm,map_zero]
    rfl

lemma drive_smul (a : Engine R X) (d : R) (M : Matrix s t R) (x : t → X) :
    drive a (d • M) x = piece a d (drive a M x) := by
  funext i
  change _ = a d (drive a M x i)
  simp only [drive_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_sum]
  rfl

lemma drive_mul [Fintype u] (a : Engine R X) (M : Matrix s t R) (N : Matrix t u R) (x : u → X) :
    drive a (M * N) x = drive a M (drive a N x) := by
  funext i
  simp only [drive_apply, Matrix.mul_apply, map_sum,map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    AddMonoidHom.finsetSum_apply _ _ (x j)

end

variable {p : Nat.Primes} {n : ℕ}

private lemma clear_mer [Finite s] [Finite t] (M : Matrix s t (Mer p)) :
    ∃ d : AInf p, IsUnit (Mer.of p d) ∧
      ∃ N : Matrix s t (AInf p), (Mer.of p d) • M = N.map (Mer.of p) := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (merDenoms p)
    (fun ij : s × t => M ij.1 ij.2)
  simp only [Algebra.smul_def] at h
  choose a e using h
  exact ⟨d, IsLocalization.map_units _ d, .of fun i j => a (i,j), Matrix.ext fun i j => (e (i,j)).symm⟩

structure Spindle (p : Nat.Primes) (n : ℕ) (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  a : Engine (CA p n) X
  l : Engine (CL p n) Y
  send : X →+ Y
  inj : Function.Injective send
  step : ∀ d x, send (a d x) = l (CL.ι d) (send x)

namespace Spindle

variable (w : Spindle p n X Y) [Fintype t]

lemma send_piece (d : CA p n) (x : s → X) :
    batch w.send (piece w.a d x) = piece w.l (CL.ι d) (batch w.send x) :=
  batch_piece (w.step d) _

lemma send_drive (M : Matrix s t (CA p n)) (z : t → X) :
    batch w.send (drive w.a M z) = drive w.l (M.map CL.ι) (batch w.send z) :=
  batch_drive (fun _ _ => w.step _) _

def Joins (M : Matrix s t (CL p n)) (x : s → X) (z : t → X) : Prop :=
  batch w.send x = drive w.l M (batch w.send z)

lemma joins_zero (M : Matrix s t (CL p n)) : w.Joins M 0 0 := by simp [Joins]

variable {w} {M : Matrix s t (CL p n)} {x : s → X} {z : t → X}

lemma joins_sum {e : Finset u} {x : u → s → X} {z : u → t → X}
    (h : ∀ i ∈ e, w.Joins M (x i) (z i)) :
    w.Joins M (∑ i ∈ e, x i) (∑ i ∈ e, z i) := by
  simp only [Joins,map_sum]
  exact Finset.sum_congr rfl h

lemma Joins.limit (h : w.Joins M x z) (d : CA p n)
    (N : Matrix s t (CL p n)) (e : CL.ι d • M = CL.ι d • N) :
    w.Joins N (piece w.a d x) (piece w.a d z) := by
  rw [Joins,send_piece,send_piece,h,← drive_smul,e,drive_smul,piece_drive]

lemma Joins.adjust {N} (h : w.Joins M x z)
    (H : Matrix t t (CA p n)) (e : M = N * H.map CL.ι) :
    w.Joins N x (drive w.a H z) := by
  rw [Joins,w.send_drive,← drive_mul,← e,h]

lemma Joins.unique [DecidableEq t] [Fintype s] [DecidableEq s]
    {M : MIso s t (CL p n)} {v : t → X}
    (h : w.Joins M.val x z) (k : w.Joins M.val x v) : z = v := by
  have e := congrArg (drive w.l M.inv) (h.symm.trans k)
  rw [← drive_mul,← drive_mul,M.inv_val,drive_one,drive_one] at e
  exact batch_inj w.inj e

lemma joins_scaled {d : CA p n} (hd : IsUnit (CL.ι d))
    (A : Matrix s t (CA p n)) (e : CL.ι d • M = A.map CL.ι) :
    w.Joins M x z ↔ piece w.a d x = drive w.a A z := by
  rw [← (batch_inj w.inj).eq_iff, w.send_piece,w.send_drive,← e,drive_smul]
  refine ⟨congrArg _, fun k => ?_⟩
  have e := congrArg (piece w.l hd.unit.inv) k
  rw [← piece_mul,← piece_mul,
    show _ * CL.ι d = 1 from hd.unit.inv_val,piece_one,piece_one] at e
  exact e

lemma joins_mer {M : Matrix s t (Mer p)}
    (d : AInf p) (u : IsUnit (Mer.of p d)) (N : Matrix s t (AInf p))
    (e : Mer.of p d • M = N.map (Mer.of p)) :
    w.Joins (M.map (cl n)) x z ↔
      piece w.a (ca n d) x = drive w.a (N.map (ca n)) z := by
  refine joins_scaled (by rw [← cl_of]; exact u.map _) _ ?_
  rw [← cl_matrix,← e,← cl_of]
  exact Matrix.ext fun _ _ => (map_mul (cl n) _ _).symm

lemma Joins.advance [Finite s] {M : Matrix s t (Mer p)} (h : w.Joins (M.map (cl n)) x z)
    {f : X →+ X} {j : ℤ}
    (l : ∀ d v, f (w.a (ca n d) v) = w.a (ca n ((AInf.phi ^ j) d)) (f v)) :
    w.Joins ((M.map (Mer.phi p j)).map (cl n)) (batch f x) (batch f z) := by
  obtain ⟨d,u,N,e⟩ := clear_mer M
  rw [joins_mer ((AInf.phi ^ j) d) (by rw [← Mer.phi_of]; exact u.map _)
    (N.map ⇑(AInf.phi ^ j))]
  · rw [← batch_piece (l d), (joins_mer d u N e).mp h]
    exact batch_drive (fun _ _ => l _) _
  · rw [← Mer.phi_of]
    calc
      _ = (Mer.of p d • M).map (Mer.phi p j) := Matrix.ext fun _ _ => (map_mul _ _ _).symm
      _ = _ := by rw [e]; exact Matrix.ext fun _ _ => Mer.phi_of ..

end Spindle

variable (a : Engine (CA p n) X)

def shard (f : X →+ X) (U V : Day p) : X →+ X :=
  (a (V.light n)).comp (f.comp (a (U.light n)))

structure Lit (f : X →+ X) (J : Slope) : Prop where
  color : ∀ s v, f (a (color n s) v) = a (color n s) (f v)
  off (U V) : (¬ ∃ j, Day.Meets J U V j) → ∀ v, shard a f U V v = 0
  on {U V j} : Day.Meets J U V j →
    ∀ d v, shard a f U V (a (ca n d) v) =
      a (ca n ((AInf.phi ^ j) d)) (shard a f U V v)

namespace Day

def panel (U : Day p) : X →+ X := a (U.light n)

abbrev part (U : Day p) := piece (s := s) a (U.light n)

lemma panel_comm (U : Day p) (d v) : U.panel a (a d v) = a d (U.panel a v) :=
  DFunLike.congr_fun (show a (U.light n) * a d = a d * a (U.light n) by
    rw [← map_mul, ← map_mul,mul_comm]) v

lemma part_twice (U : Day p) (x : s → X) : U.part a (U.part a x) = U.part a x := by
  unfold part
  rw [← piece_mul,U.light_idem]

end Day

section
variable (f : X →+ X) (U V : Day p) (x : s → X)

lemma batch_shard :
    batch (shard a f U V) x = V.part a (batch f (U.part a x)) := rfl

lemma shard_in :
    batch (shard a f U V) (U.part a x) = batch (shard a f U V) x := by
  rw [batch_shard,U.part_twice,batch_shard]

lemma shard_out :
    V.part a (batch (shard a f U V) x) = batch (shard a f U V) x := by
  rw [batch_shard,V.part_twice]

lemma Calendar.total (K : Calendar p) :
    ∑ i, (K.day i).part a x = x := by
  unfold Day.part
  rw [← piece_sum,K.light,piece_one]

lemma Calendar.shards (K : Calendar p) :
    ∑ i, batch (shard a f (K.day i) V) x = V.part a (batch f x) := by
  simp only [batch_shard,← map_sum,K.total]
end

variable {a} {f : X →+ X} {J : Slope}

lemma Lit.shade (h : Lit a f J) {d} (m : d ∈ colors p n) :
    ∀ x, f (a d x) = a d (f x) := by
  induction m using Subring.closure_induction with
  | mem d m => obtain ⟨s,rfl⟩ := m; exact h.color s
  | zero => intro; simp
  | one => intro; rw [map_one]; rfl
  | neg d _ ih =>
    intro v
    rw [map_neg]
    change f (-a d v) = -a d _
    rw [map_neg,ih]
  | add d e _ _ ih jh =>
    intro v
    rw [map_add]
    change f (a d v + a e v) = a d _ + a e _
    rw [map_add,ih,jh]
  | mul _ _ _ _ ih jh => intro; simp [ih,jh]

lemma Lit.shard_shade (h : Lit a f J) (U V : Day p) {d} (m : d ∈ colors p n) (x) :
    shard a f U V (a d x) = a d (shard a f U V x) := by
  change V.panel a (f (U.panel a _)) = _
  rw [U.panel_comm,h.shade m,V.panel_comm]
  rfl

namespace Spindle
variable {s : Type} [Fintype s] [DecidableEq s] {w : Spindle p n X Y}
  {U V : Day p} {j : ℤ} {b c : Rotation p n s} {e z : s → X}

open Rotation

/-- Transfer a frame equation in the hub coordinates on one shard. -/
lemma Joins.cross (h : w.Joins b.hub.val e z)
    (l : Lit w.a f J) (q : Day.Meets J U V j)
    {M} (spt : b.Supports c U V j M) :
    w.Joins c.hub.val (batch (shard w.a f U V) e)
      (drive w.a (M.map (ca n)) (batch (shard w.a f U V) z)) := by
  obtain ⟨-,A,B,r,t,m⟩ := spt
  have east := h.limit (U.light n) (A.val.map (cl n))
    (U.light_cl_mat_eq fun w hw => congrArg MIso.val (r w hw))
  have west := east.advance (l.on q)
  rw [show piece _ (U.light n) = U.part w.a (s := s) from rfl,
    shard_in,shard_in] at west
  have mid := west.adjust (N := B.val.map (cl n)) (M.map (ca n)) (by
    rw [← cl_matrix,m,← Matrix.map_mul,B.val_inv_mul]
    rfl)
  have fin := mid.limit (V.light n) c.hub.val
    (V.light_cl_mat_eq fun w hw => congrArg MIso.val (t w hw).symm)
  rw [piece_drive,show piece _ (V.light n) = V.part w.a (s := s) from rfl,
    shard_out,shard_out] at fin
  exact fin

/-- The shift is factored out on the witness side. -/
structure BeamShift (w : Spindle p n X Y) where
  move : X →+ X
  inj : Function.Injective move
  step : ∀ d x, move (w.a d x) = w.a d (move x)

namespace BeamShift
variable (sft : BeamShift w)

/-- e has normalized witness z. -/
def Shown (b : Rotation p n s) (e z : s → X) : Prop :=
  w.Joins b.hub.val (drive w.a b.dial.inv e) (batch sft.move z)

lemma shown_zero : sft.Shown b 0 0 := by
  rw [Shown,map_zero,map_zero]; exact w.joins_zero _

variable {sft}

lemma shown_sum {D : Finset u} {e z : u → s → X}
    (h : ∀ i ∈ D, sft.Shown b (e i) (z i)) :
    sft.Shown b (∑ i ∈ D, e i) (∑ i ∈ D, z i) := by
  rw [Shown,map_sum,map_sum]
  exact joins_sum h

lemma Shown.unique {z'} (h : sft.Shown b e z) (g : sft.Shown b e z') : z = z' :=
  batch_inj sft.inj (Joins.unique h g)

lemma Shown.part (h : sft.Shown b e z) (d : CA p n) :
    sft.Shown b (piece w.a d e) (piece w.a d z) := by
  rw [Shown,← piece_drive,batch_piece (sft.step d)]
  exact Joins.limit h d _ rfl

omit [DecidableEq s] in
private lemma send_move_drive (sft : BeamShift w) (M : Matrix s s (CA p n)) (z) :
    batch w.send (batch sft.move (drive w.a M z)) =
      drive w.l (M.map CL.ι) (batch w.send (batch sft.move z)) := by
  rw [← send_drive,batch_drive (M := M) (N := M) (b := w.a)
    (fun _ _ => sft.step _)]

lemma shown_iff :
    sft.Shown b e z ↔
      w.Joins (b.grid.val.map CL.simple) e (batch sft.move (drive w.a b.twist.val z)) := by
  rw [Shown,Joins,Joins,w.send_drive,send_move_drive,
    hub,MIso.val_mul,MIso.val_mul,drive_mul,drive_mul]
  change drive w.l (b.dial.map CL.ι).inv _ =
      drive w.l (b.dial.map CL.ι).inv _ ↔ _
  suffices hi : Function.Injective (drive w.l (b.dial.map CL.ι).inv) from hi.eq_iff
  intro x y h
  have t := congrArg (drive w.l (b.dial.map CL.ι).val) h
  rw [← drive_mul,← drive_mul,MIso.val_inv,drive_one,drive_one] at t
  exact t

lemma shows_iff :
    (∃ z, sft.Shown b e z) ↔
      ∃ z, w.Joins (b.grid.val.map CL.simple) e (batch sft.move z) := by
  simp only [shown_iff]
  refine ⟨fun ⟨_,h⟩ => ⟨_,h⟩, ?_⟩
  rintro ⟨z,h⟩
  refine ⟨drive w.a b.twist.inv z, ?_⟩
  rw [← drive_mul,MIso.val_inv,drive_one]
  exact h

/-- A pair of operators, at the top and unshifted. -/
structure Paired (sft : BeamShift w) (high low : X →+ X) (J : Slope) : Prop where
  high_lit : Lit w.a high J
  square : ∀ x, high (sft.move x) = sft.move (low x)

variable {high low : X →+ X}

namespace Paired

lemma shard_sq (h : sft.Paired high low J) (x) :
    shard w.a high U V (sft.move x) = sft.move (shard w.a low U V x) := by
  change w.a _ (high (w.a _ (sft.move x))) = sft.move (w.a _ (low (w.a _ x)))
  rw [← sft.step,h.square,← sft.step]

lemma transfer_shard (h : sft.Paired high low J) (e0 : sft.Shown b e z)
    {M} (hm : (∃ j, Day.Meets J U V j) →
      ∃ j, Day.Meets J U V j ∧ b.Supports c U V j M) :
    sft.Shown c (batch (shard w.a high U V) e)
      (drive w.a (M.map (ca n)) (batch (shard w.a low U V) z)) := by
  by_cases has : ∃ j, Day.Meets J U V j
  · obtain ⟨j,q,m⟩ := hm has
    have r := Joins.cross e0 h.high_lit q m
    rw [Shown]
    have left : batch (shard w.a high U V) (drive w.a b.dial.inv e) =
        drive w.a c.dial.inv (batch (shard w.a high U V) e) := by
      rw [m.1]
      exact batch_drive (fun _ _ => h.high_lit.shard_shade U V (c.dial_inv _ _)) e
    have sq : batch (shard w.a high U V) (batch sft.move z) =
        batch sft.move (batch (shard w.a low U V) z) :=
      funext fun _ => h.shard_sq _
    rw [left,sq] at r
    rw [batch_drive (b := w.a) (N := M.map (ca n)) (fun _ _ => sft.step _)]
    exact r
  · have left : batch (shard w.a high U V) e = 0 :=
      funext fun _ => h.high_lit.off U V has _
    have zap x : shard w.a low U V x = 0 :=
      sft.inj ((h.shard_sq _).symm.trans ((h.high_lit.off U V has _).trans (map_zero _).symm))
    have right : batch (shard w.a low U V) z = 0 := funext fun _ => zap _
    rw [left,right,map_zero]
    exact sft.shown_zero

theorem transfer (h : sft.Paired high low J)
    (K : Calendar p)
    (m : ∀ u v j, Day.Meets J (K.day u) (K.day v) j →
      b.Carries c (K.day u) (K.day v) j)
    (e0 : ∃ z, sft.Shown b e z) : ∃ v, sft.Shown c (batch high e) v := by
  obtain ⟨z,e0⟩ := e0
  have one (u v) : ∃ g, sft.Shown c (batch (shard w.a high (K.day u) (K.day v)) e) g := by
    by_cases q : ∃ j, Day.Meets J (K.day u) (K.day v) j
    · obtain ⟨j,q⟩ := q
      obtain ⟨M,d⟩ := m _ _ _ q
      exact ⟨_, h.transfer_shard e0 (M := M) (fun _ => ⟨_,q,d⟩)⟩
    · exact ⟨_, h.transfer_shard e0 (M := 0) (fun k => (q k).elim)⟩
  choose g hg using one
  refine ⟨∑ v, ∑ u, g u v, ?_⟩
  rw [← K.total w.a (batch high e)]
  refine shown_sum fun v _ => ?_
  rw [← K.shards]
  exact shown_sum fun u _ => hg _ _

/-- Into an exactly matching target day, normalized witnesses are
transformed coordinatewise. -/
theorem exact_day (h : sft.Paired high low J)
    (K : Calendar p)
    (m : ∀ u j, Day.Meets J (K.day u) V j →
      b.Supports c (K.day u) V j 1)
    (e0 : sft.Shown b e z) {v} (v0 : sft.Shown c (batch high e) v) :
    V.part w.a v = V.part w.a (batch low z) := by
  apply Shown.unique (v0.part (V.light n))
  change sft.Shown _ (V.part w.a _) _
  rw [← K.shards,← K.shards]
  refine shown_sum fun u _ => ?_
  have sh := h.transfer_shard e0 (U := K.day u) (V := V) (M := 1)
    (fun ⟨_,q⟩ => ⟨_,q,m _ _ q⟩)
  rwa [Matrix.map_one _ (map_zero _) (map_one _),drive_one] at sh

end Paired
end BeamShift
end Spindle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
