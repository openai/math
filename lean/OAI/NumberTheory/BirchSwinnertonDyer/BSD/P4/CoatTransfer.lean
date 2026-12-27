module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin.CoatAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OperationPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsReindex

/-!
# Moving between Tate presentations

* `Leg.Cover`: `Cover b x y` means y is (up to weave) x coated
  with Tate letters. At sensors we can strip y back to x by an
  invertible arrow with the corresponding leg fee.
* `Station.Relabel`: ability to perform a given permutation
  of matrix coordinates.
* At the ordinary station, `Model.promote` moves to any
  new cover with higher (or equal) legs, by just such an
  operation. `promote_test`: after stripping, it does nothing
  to points at sensors except increase their twist.
-/

@[expose] public section
noncomputable section

/-! ## Operations on covers -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Leg

open P2 Log WW

variable {α β I J : Type} {b : Budget α} {c : Budget β}
variable {x y z u v : α → Wrd I}

/-- A coat up to weave. -/
structure Cover (b : Budget α) (x y : α → Wrd I) extends Coat b I where
  weave (i) : Weave (y i) (toCoat.onWord x i)

namespace Cover

/-- On matrix coordinates, the bijection stripping off the Tate part. -/
def e (s : Cover b x y) (i) : (y i).ι ≃ (x i).ι :=
  (s.weave i).e.trans (s.perm x i)

theorem e_apply (s : Cover b x y) (i) (k) : s.e i k = ((s.weave i).e k).1 := rfl

@[simps toCoat]
def id (b : Budget α) (x : α → Wrd I) : Cover b x x where
  toCoat := .one b I
  weave _ := (Weave.rUnit _).symm

@[simp] lemma e_id (x : α → Wrd I) (i) : (id b x).e i = .refl _ := Equiv.ext fun _ => rfl

@[simps toCoat]
def basic (s : Coat b I) (x : α → Wrd I) : Cover b x (s.onWord x) where
  toCoat := s
  weave _ := .refl _

@[simp] lemma e_basic (s : Coat b I) (x : α → Wrd I) (i) :
    (basic s x).e i = s.perm x i :=
  Equiv.ext fun _ => rfl

variable (s : Cover b x y)

@[simps toCoat]
def pull (r : β → α) (h : (b.comp r).LinLe c) : Cover c (x ∘ r) (y ∘ r) where
  toCoat := s.toCoat.pull r h
  weave i := s.weave (r i)

@[simp] lemma e_pull (r : β → α) (h : (b.comp r).LinLe c) (i) :
    (s.pull r h).e i = s.e (r i) := Equiv.ext fun _ => rfl

@[simps toCoat]
def reaxis (σ : I ↪ J) : Cover b (fun i => (x i).reaxis σ) (fun i => (y i).reaxis σ) where
  toCoat := s.toCoat.reaxis σ
  weave i := ((s.weave i).reaxis σ).trans <|
     .prod (.refl ((x i).reaxis σ)) (.ofEq (Satin.word_reaxis (s.satin i) σ).symm)

@[simp] lemma e_reaxis (σ : I ↪ J) (i) :
    (s.reaxis σ).e i = s.e i := Equiv.ext fun _ => rfl

@[simps toCoat]
def trans (t : Cover b y z) : Cover b x z where
  toCoat := s.toCoat.mul t.toCoat
  weave i := (t.weave i).trans <| ((s.weave i).prod (.refl _)).trans (.assoc _ _ _)

@[simp] lemma e_trans (t : Cover b y z) (i) :
    (s.trans t).e i = (t.e i).trans (s.e i) := Equiv.ext fun _ => rfl

@[simps toCoat]
def mul (t : Cover b u v) : Cover b (fun i => x i * u i) (fun i => y i * v i) where
  toCoat := s.toCoat.mul t.toCoat
  weave i := ((s.weave i).prod (t.weave i)).trans (.interchange _ _ _ _)

@[simp] lemma e_mul (t : Cover b u v) (i) :
    (s.mul t).e i = (s.e i).prodCongr (t.e i) := Equiv.ext fun _ => rfl

variable (w : α → Wrd I)

@[simps toCoat]
def left : Cover b (fun i => w i * x i) (fun i => w i * y i) where
  toCoat := s.toCoat
  weave i := ((Weave.refl _).prod (s.weave i)).trans (Weave.assoc _ _ _).symm

@[simps toCoat]
def right : Cover b (fun i => x i * w i) (fun i => y i * w i) where
  toCoat := s.toCoat
  weave i := ((s.weave i).prod (.refl _)).trans (.rightSwap _ _ _)

@[simp] lemma e_left (i) :
    (s.left w).e i = (Equiv.refl _).prodCongr (s.e i) := Equiv.ext fun _ => rfl

@[simp] lemma e_right (i) :
    (s.right w).e i = (s.e i).prodCongr (Equiv.refl _) := Equiv.ext fun _ => rfl

end Cover
end BSD.P4.Leg

/-! ## Stripping a cover at sensors -/

namespace BSD.P4.Leg

open P2 Log WW

variable {α β I J : Type} {b : Budget α} {c : Budget β}
variable {x y z u v : α → Wrd I}

namespace Cover

variable (s : Cover b x y) (i : α)

/-- Stripping syntax. -/
def strip : WOp (y i) (x i) :=
  .comp (.weave (s.weave i)) (s.peel x i)

def dress : WOp (x i) (y i) :=
  .comp (s.wrap x i) (.weave (s.weave i).symm)

@[simp] lemma cost_strip : (s.strip i).cost = s.fee.eval i := by
  rw [strip, WOp.cost_comp, WOp.cost_weave, Coat.cost_peel, zero_add]

@[simp] lemma cost_dress : (s.dress i).cost = -(s.fee.eval i) := by
  rw [dress, WOp.cost_comp, WOp.cost_weave, Coat.cost_wrap, add_zero]

variable (p : Nat.Primes)

lemma keyed_strip : WOp.Keyed p .glob (STw.ofTT p (s.fee.eval i)) (s.strip i) :=
  ⟨by simp [WOp.Single, strip],
   (WOp.weave_avail _).comp (Satin.uncoat_avail (s.satin i) (x i)), by rw [cost_strip]⟩

lemma keyed_dress : WOp.Keyed p .glob (-STw.ofTT p (s.fee.eval i)) (s.dress i) :=
  ⟨by simp [WOp.Single, dress],
   (Satin.encoat_avail (s.satin i) (x i)).comp (WOp.weave_avail _), by rw [cost_dress, map_neg]⟩

lemma mat_weave {x y : Wrd I} (w : Weave x y) (l) :
    (WOp.weave w).mat p l = Satin.perm _ w.e :=
  (WOp.mat_weave ..).trans (Satin.cast_perm ..)

lemma mat_strip (l) : (s.strip i).mat p l = Satin.perm _ (s.e i) := by
  rw [strip, WOp.mat_comp, mat_weave, Coat.mat_peel, Satin.perm_mul_perm]
  rfl

lemma mat_dress (l) : (s.dress i).mat p l = Satin.perm _ (s.e i).symm := by
  rw [dress, WOp.mat_comp, mat_weave, Coat.mat_wrap, Weave.e_symm, Satin.perm_mul_perm]
  rfl

open _root_.CategoryTheory CategoryTheory SharedCat

variable [Finite I] [LinearOrder I] {R : Realization} [R.World] {p} (S : Sense R p I)

/-- Sensor comparison, from covered word to original. -/
def change : Sat (S.X (y i)) (S.X (x i)) (STw.ofTT p (s.fee.eval i)) :=
  (s.keyed_strip i p).xact S

lemma inv_change : (s.change i S).IsInvertible :=
  ((s.keyed_strip i p).invertedBy (s.keyed_dress i p)
    (by simp) rfl (by simp)
    (by simp [mat_strip, mat_dress])
    (by simp [mat_strip, mat_dress])).isInvertible_of_zero (by simp)

variable {i S}

lemma pt_square (t : Cover b u v)
    {f : WOp (x i) (u i)} {g : WOp (y i) (v i)}
    {k : WKey I} {d h : STw p I}
    (hf : WOp.Keyed p k d f) (hg : WOp.Keyed p k h g)
    (hk : k.WFAt p) {ps} (hp : k.scuts p = ps)
    (hc : STw.ofTT p (s.fee.eval i) + d = h + STw.ofTT p (t.fee.eval i))
    (he : ∀ l, g.mat p l = (f.mat p l).submatrix (t.e i) (s.e i))
    (a : Pt (S.slot (y i) ps)) :
    (hf.act S ps).pt (((s.change i S).qslot ps).pt a) =
      ((t.change i S).qslot ps).pt ((hg.act S ps).pt a) := by
  unfold change
  rw [WOp.Keyed.qslot, WOp.Keyed.qslot]
  refine (s.keyed_strip i p).of_glob.sq hf hg (t.keyed_strip i p).of_glob hk hp hc (fun l => ?_) a
  rw [mat_strip, mat_strip, he, Satin.mul_perm, Satin.perm_mul]
  ext
  simp

lemma pt_le (t : Cover b x z) (hle : s.legs ≤ t.legs)
    {g : WOp (y i) (z i)} (hg : WOp.Keyed p .glob 0 g)
    (he : ∀ l, g.mat p l = Satin.perm _ ((s.e i).trans (t.e i).symm))
    (a : Pt (S.X (y i))) :
    (s.change i S).pt a ≤ (t.change i S).pt ((hg.xact S).pt a) := by
  change (WOp.Keyed.act S (s.keyed_strip i p) []).pt a ≤
    (WOp.Keyed.act S (t.keyed_strip i p) []).pt ((hg.act S []).pt a)
  rw [← Sat.pt_comp, ← WOp.Keyed.act_comp S [] hg (t.keyed_strip i p)]
  refine (s.keyed_strip i p).pt_le (S := S) (hg.comp (t.keyed_strip i p))
    (by simp) rfl ?_ (fun l => ?_) a
  · rw [zero_add]
    exact (STw.ofTT p).monotone' ((LegTwist.evalHom b i).monotone' (LegTwist.legs.monotone' hle))
  · simp [mat_strip, he, Equiv.trans_assoc]

lemma pt_id (a : Pt (S.X (x i))) : ((id b x).change i S).pt a = a := by
  let h := (id b x).keyed_strip i p
  let k : WOp.Keyed p (I := I) .glob 0 (.id (x i)) := .id
  have e := h.pt_eq (S := S) k (by simp) rfl (by simp [Coat.fee]; rfl) (by simp [mat_strip]) a
  rw [WOp.Keyed.act_id, Sat.pt_id] at e
  exact e

end Cover
end BSD.P4.Leg

/-! ## Permutations between coated words -/

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Leg WW
open scoped Kronecker

variable {R : Realization} [R.World]
variable {α β I : Type} [LinearOrder I]
variable {b : Budget α} {B : α → AxBlock ℝ I}
variable {x y z : α → Wrd I}

namespace Station

variable [Finite I] {T : Type} [AddCommGroup T] [PartialOrder T]
variable [IsOrderedAddMonoid T] {D : Dial b I T}

/-- Ability to perform this permutation of matrix coordinates.
Not an invertibility assertion. -/
def Relabel (S : Station R B D) (x y : α → Wrd I) (f : ∀ i, (x i).ι ≃ (y i).ι) : Prop :=
  S.WorksCoeff x y (fun i => Satin.perm ℤ (f i))

namespace Relabel

variable {S : Station R B D} {f : ∀ i, (x i).ι ≃ (y i).ι} {g : ∀ i, (y i).ι ≃ (z i).ι}

lemma trans (h : S.Relabel x y f) (k : S.Relabel y z g) :
    S.Relabel x z (fun i => (f i).trans (g i)) := by
  simpa only [Relabel, Satin.perm_mul_perm] using WorksCoeff.mul k h

lemma congr (h : S.Relabel x y f) {f' : ∀ i, (x i).ι ≃ (y i).ι}
    (he : ∀ i a, f i a = f' i a) : S.Relabel x y f' := by
  rwa [← show f = f' from funext fun i => Equiv.ext (he i)]

variable [S.Standard]

lemma weave (hx : S.Valid x) (hy : S.Valid y) (w : ∀ i, Weave (x i) (y i)) :
    S.Relabel x y (fun i => (w i).e) :=
  S.weave hx hy w

lemma left (hz : S.Valid z) (h : S.Relabel x y f) :
    S.Relabel (fun i => z i * x i) (fun i => z i * y i)
      (fun i => (Equiv.refl _).prodCongr (f i)) := by
  let k := weave hz hz (fun i => .refl _)
  simpa only [Relabel, Weave.e_refl, Satin.perm_kronecker_perm] using WorksCoeff.kron k h

section
variable (S) [S.Basic] (j : I)
variable {c : α → ℝ} (hc : Lin b.u c)
variable (hm : S.Valid (fun i => .ins (.minus Primary.tate) j (c i)))
variable (hp : S.Valid (fun i => .ins (.plus Primary.tate) j (c i)))
include hc hm hp

lemma tpair_eval (f : ∀ i, (tpair j (c i) (c i)).ι ≃ Unit) :
    S.Relabel (fun i => tpair j (c i) (c i)) (fun _ => 1) f := by
  refine (S.ev_ins (.plus _) _ _ hc hp hm).coeff fun i p => ?_
  rw [WOp.mat_ev, Satin.cast_perm]
  ext k l
  rw [Satin.perm_apply]
  simp
  rw [ite_eq_left, ite_eq_left] <;> rfl

lemma tpair_coev (f : ∀ i, Unit ≃ (tpair j (c i) (c i)).ι) :
    S.Relabel (fun _ => 1) (fun i => tpair j (c i) (c i)) f := by
  refine (S.coev_ins (.minus _) _ _ hc hm hp).coeff fun i p => ?_
  rw [WOp.mat_coev, Satin.cast_perm]
  ext k l
  rw [Satin.perm_apply]
  simp
  rw [ite_eq_left, ite_eq_left]; exact Prod.ext rfl rfl; rfl

lemma tpair_grow [S.Ports] (d : α → ℝ) (hd : S.Valid (fun i => .ins (.plus Primary.tate) j (d i)))
    (hl : ∀ i, c i ≤ d i) (f : ∀ i, Unit ≃ (tpair j (c i) (d i)).ι) :
    S.Relabel (fun _ => 1) (fun i => tpair j (c i) (d i)) f := by
  have k : S.Relabel (fun i => .ins (.plus Primary.tate) j (c i))
      (fun i => .ins (.plus Primary.tate) j (d i)) (fun i => .refl _) :=
    (Ports.cutoff (.plus _) _ _ _ hl hp hd).coeff (by simp)
  exact (tpair_coev S j hc hm hp f).trans (left hm k)

lemma grow [S.Ports] (d : α → ℝ) (hd : S.Valid (fun i => .ins (.plus Primary.tate) j (d i)))
    (hl : ∀ i, c i ≤ d i) (hx : S.Valid x) :
    S.Relabel x (Satin.coat x (fun i => .pair j (c i) (d i)))
      (fun _ => (Satin.strip _ _).symm) := by
  let k := tpair_grow S j hc hm hp d hd hl
    (fun i => Equiv.ofUnique Unit (Satin.pair j (c i) (d i)).word.ι)
  have p := (weave hx (S.valid_mul hx (S.valid_one hx))
    (fun i => (Weave.rUnit _).symm)).trans (left hx k)
  refine p.congr fun i a => Prod.ext rfl ?_
  exact @Subsingleton.elim (Satin.pair j (c i) (d i)).word.ι _ _ _

lemma erase (hx : S.Valid x) :
    S.Relabel (Satin.coat x (fun i => .pair j (c i) (c i))) x
      (fun _ => Satin.strip _ _) := by
  let k := tpair_eval S j hc hm hp (fun i => Equiv.ofUnique (Satin.pair j (c i) (c i)).word.ι Unit)
  have p := (left hx k).trans (weave (S.valid_mul hx (S.valid_one hx)) hx (fun i => Weave.rUnit _))
  exact p.congr fun _ _ => rfl

end

end Relabel
end Station

namespace Model

variable [Fintype I] (M : Model R) [M.Full]

open Station.Relabel

/-- Implement the promotion mechanism of `Shuttle`
in terms of working permutation operations. -/
def shuttle (b : Budget α) (B : α → AxBlock ℝ I) : Satin.Shuttle b I where
  valid := M.Valid b B
  add hw h := hw.mul (Coat.valid_satin hw.allows h)
  rel := (M.station b B).Relabel
  trans := trans
  weave := Station.Relabel.weave (S := M.station b B)
  grow hb _ hw j _ d hc hd hl :=
    Station.Relabel.grow (M.station b B) j hc
      (M.valid hb hw.allows (.ins _ _ hc)) (M.valid hb hw.allows (.ins _ _ hc))
      d (M.valid hb hw.allows (.ins _ _ hd)) hl hw
  erase hb _ hw j _ hc :=
    erase (M.station b B) j hc
      (M.valid hb hw.allows (.ins _ _ hc)) (M.valid hb hw.allows (.ins _ _ hc)) hw

omit [M.Full] in
lemma station_reindex (r : β → α) :
    (M.station b B).Reindex r .rfl (M.station (b.comp r) (B ∘ r))
      (Twist.reindexMap r (.refl _)) where
  eval _ _ := rfl
  rays := Twist.reindexMap_rays _ _
  valid h := ModelPlan.Valid.comp h r
  fits hw := ⟨M.reindex hw r .rfl, M.reindex_test hw r .rfl⟩

/-- Promotion works between any two presentations of increasing legs. -/
theorem promo (hx : M.Valid b B x) (s t : Coat b I) (h : s.legs ≤ t.legs) :
    (M.station b B).Relabel (s.onWord x) (t.onWord x)
      (fun i => Satin.switch (x i) (s.satin i) (t.satin i)) := by
  obtain ⟨κ, hκ, π, hπ⟩ := Coat.exists_partition_promote s t h
  let A (j : κ) := {i | π i = j}
  refine Station.works_cover A (fun i => ⟨π i, rfl⟩) Gate.wf_glob
    (s.valid hx) (t.valid hx) (fun j => ?_)
  let r : A j → α := Subtype.val
  apply (M.station_reindex (B := B) r).pullWorks
  rw [(M.station_reindex (B := B) r).zero]
  exact hπ j r (fun i => i.property) .rfl (M.shuttle _ (B ∘ r)) (x ∘ r) (hx.comp r)

end Model
end BSD.P4

/-! ## Promotion laws -/

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {R : Realization} [R.World]
variable {α I : Type} [LinearOrder I]
variable {b : Budget α} {B : α → AxBlock ℝ I}
variable {x y z w : α → Wrd I}

namespace Station.Works

variable [Finite I] {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D} {k : Gate b I} {d : T}
variable {f : ∀ i, WOp (x i) (y i)}

lemma keyed (hf : S.Works k d f) (s : Sonde R b B) :
    WOp.Keyed s.p (k.key s.i) ((s.tw D).lin d) (f s.i) :=
  ⟨hf.single _, hf.avail _, (STw.ofTT _).monotone' (hf.cost _)⟩

lemma keyed0 (hf : S.Works k 0 f) (s : Sonde R b B) :
    WOp.Keyed s.p (k.key s.i) 0 (f s.i) := by simpa using hf.keyed s

lemma test_pt0 (hf : S.Works .glob 0 f) (s : Sonde R b B) (v : Pt (S.X x)) :
    ((S.scan hf.tgt).test s).pt (v.ap (S.evalX0 f)) =
      ((hf.keyed0 s).xact s.sense).pt (((S.scan hf.src).test s).pt v) := by
  rw [show v.ap (S.evalX0 f) = (S.evalX 0 f).pt v from Sat.ap_nat _ _]
  refine Pt.eq_of_common ((hf.has.relX s).pt v) ?_ (by simp)
  exact Sat.pt_relax _ (hf.keyed0 s).cost _

end Station.Works

namespace Model

variable [Fintype I] (M : Model R) [M.Full]
variable (s : Cover b x y) (t : Cover b x z)

lemma promotes (hx : M.Valid b B x) (hy : M.Valid b B y) (hz : M.Valid b B z)
    (h : s.legs ≤ t.legs) :
    (M.station b B).Relabel y z (fun i => (s.e i).trans (t.e i).symm) := by
  have p := M.promo hx s.toCoat t.toCoat h
  have l := Station.Relabel.weave (S := M.station b B) hy (s.valid hx) s.weave
  have r := Station.Relabel.weave (S := M.station b B) (t.valid hx) hz (fun i => (t.weave i).symm)
  exact ((l.trans p).trans r).congr (fun _ _ => rfl)

/-- Transition between ordinary slices. -/
def promote (B : α → AxBlock ℝ I) (s : Cover b x y) (t : Cover b x z) :
    M.X b B y ⟶ M.X b B z :=
  (M.station b B).ofMatrix y z (fun i => Satin.perm _ ((s.e i).trans (t.e i).symm))

omit [M.Full] in
lemma promote_id (hy : M.Valid b B y) : M.promote B s s = 𝟙 _ := by
  simpa [promote] using! Station.WorksCoeff.ofMatrix_one (S := M.station b B) hy

variable (hx : M.Valid b B x) (hy : M.Valid b B y) (hz : M.Valid b B z)
include hx hy hz

lemma promote_trans (u : Cover b x w) (hw : M.Valid b B w)
    (h : s.legs ≤ t.legs) (k : t.legs ≤ u.legs) :
    M.promote B s u = M.promote B s t ≫ M.promote B t u := by
  have eq (i) : ((s.e i).trans (t.e i).symm).trans ((t.e i).trans (u.e i).symm) =
      (s.e i).trans (u.e i).symm := Equiv.ext fun _ => by simp
  simpa [promote, eq] using! Station.WorksCoeff.ofMatrix_mul
    (M.promotes t u hx hz hw k) (M.promotes s t hx hy hz h)

def promotion (e : s.legs = t.legs) : M.X b B y ≅ M.X b B z where
  hom := M.promote B s t
  inv := M.promote B t s
  hom_inv_id := (M.promote_trans s t hx hy hz s hy e.le e.ge).symm.trans (M.promote_id s hy)
  inv_hom_id := (M.promote_trans t s hx hz hy t hz e.ge e.le).symm.trans (M.promote_id t hz)

lemma promote_test (h : s.legs ≤ t.legs) (q : Sonde R b B) (v : Pt (M.X b B y)) :
    (s.change q.i q.sense).pt (((M.scan hy).test q).pt v) ≤
      (t.change q.i q.sense).pt (((M.scan hz).test q).pt (v.ap (M.promote B s t))) := by
  have p := M.promotes s t hx hy hz h
  unfold Station.Relabel Station.WorksCoeff at p
  have e := p.test_pt0 q v
  change ((M.scan hz).test q).pt (v.ap (M.promote B s t)) = _ at e
  rw [e]
  exact s.pt_le t h (p.keyed0 q) (fun _ => Satin.cast_perm ..) _

end Model
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
