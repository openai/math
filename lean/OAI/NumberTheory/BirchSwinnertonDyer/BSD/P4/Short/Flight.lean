module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Courier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Slick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Courier flight

Allow arbitrary words in the background; these need not be
disjoint from the flight in terms of axes! At arch-marked
ends, verifies that after washing it is just a vertical.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Short
open P2 Log SharedCat

variable {R : Realization} [R.World]
    {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {o : Ends I} {E : Edge b.u}
    {w : α → Wrd Unit} {a : α → Wrd I}
    {B : α → AxBlock ℝ I} {P : Panel b I}


abbrev loadOn (w : α → Wrd Unit) (a : α → Wrd I) (x : I) (i : α) :=
  post (w i) x * a i

abbrev pack (w : α → Wrd Unit) (a : Yarn α I) (x : I) :=
  ((unary w).reaxis (place x)).times a

abbrev loadDry (w : α → Wrd Unit) (z : Yarn α I) (i) :=
  WW.base (w i).ι * z.dry i

abbrev packWash (w : α → Wrd Unit) (z : Yarn α I) (j : I) :
    WashAll (pack w z j).keys (loadOn w z.word j) (loadDry w z) :=
  (pack w z j).wash

omit [Finite I] [LinearOrder I] in
lemma pack_keys [Finite I] [LinearOrder I] {w : α → Wrd Unit}
    (a : Yarn α I) (x : I) :
    (pack w a x).keys = {x} ∪ a.keys :=
  congrArg (· ∪ a.keys) Set.image_singleton

namespace Courier

variable (c : Courier w o E)

abbrev fee : Cut (OTb b I) := unaryCut o.x ⟨c.p,c.nonneg⟩

abbrev flyWith (a : α → Wrd I) (i) :
    WOp (loadOn w a o.x i) (loadOn w a o.y i) :=
  (c.fly i).right (a i)


omit [Finite I] [LinearOrder I] in
lemma single_flyWith [Finite I] [LinearOrder I] {o : Ends I} {E : Edge b.u} {w : α → Wrd Unit}
    {a : α → Wrd I} (c : Courier w o E)
    (i) : (c.flyWith a i).Single (o.key E i) :=
  (c.single i).right _

end Courier

omit [Finite I] [LinearOrder I] in
lemma Ends.wf [Finite I] [LinearOrder I] {E : Edge b.u}
    (o : Ends I) (i) (ℓ) : (o.key E i).WFAt ℓ :=
  (WKey.wfAt_edge ..).mpr ⟨o.ne,E.short.compact i⟩

lemma Ends.restr (hp : o.cut E ∈ P.cuts) (s : Sonde R b B) :
    s.sense.Restr ((o.key E s.i).scuts s.p) (P.on s) := by
  suffices h : ((o.key E s.i).scuts s.p) = [(plate s).cut (o.cut E)] by
    rw [h]
    apply s.sense.restr
    rw [Panel.on_eq]
    simpa using List.mem_map_of_mem (f:=(plate s).cut) hp
  rw [WKey.scuts_eq]
  exact congrArg (fun p => [p]) (Subtype.ext
    (congrArg (singleRail s.p).toFun (o.eval_cut E s.i).symm))

namespace Courier
variable (c : Courier w o E)

lemma allowed (hp : o.cut E ∈ P.cuts) (s : Sonde R b B) :
    Allowed s.sense (P.on s) ((plate s).lin c.fee.val) (c.flyWith a s.i) := by
  have := ((c.avail s.i).right (a s.i)).ready s.sense
  refine ⟨((c.single_flyWith s.i).admits this).heard.res (o.restr hp s), ?_⟩
  apply le_of_eq
  rw [flyWith, WOp.cost_right,c.cost]
  exact congrArg (singleRail s.p).lin (Twist.eval_unary _ _ _).symm

lemma vote {x y} (hp : o.cut E ∈ P.cuts) (h : x+c.fee.val ≤ y) :
    Vote R B P x y (c.flyWith a) :=
  ⟨fun s => (c.allowed hp s).vote (by rw [← TMap.add]; exact (plate s).monotone h)⟩


variable (z : Yarn α I)

omit [Finite I] [LinearOrder I] in
lemma packed [Finite I] [LinearOrder I] {o : Ends I} {E : Edge b.u} {w : α → Wrd Unit}
    (c : Courier w o E) (z : Yarn α I)
    (i : α) (p : Nat.Primes) (g : I → GQ)
    (h : (o.key E i).Labels g) :
    (packWash w z o.y i).hom.op.mat p g * (c.flyWith z.word i).mat p g =
      (packWash w z o.x i).hom.op.mat p g := by
  obtain ⟨t,ht⟩ := h
  have k := c.betti i p g (c.green i ⟨t,_⟩ ht.ne') 0 0
  simp only [WAtom.bettiOut_mat,WW.coeff_act_reaxis] at k

  have m (j : I) : (packWash w z j i).hom.op.mat p g =
      Matrix.kroneckerMap (· * ·) ((w i).coeff.act p (ArchSector.ofRep (g j)).gal)
        ((z.wash i).hom.op.mat p g) := by
    have a := WOp.mat_tensor (((unary w).wash i).hom.op.reaxis (place j)) p g (z.wash i).hom.op
    rw [WOp.mat_reaxis] at a
    exact a
  rw [m,m,flyWith,WOp.mat_right]
  erw [← Matrix.mul_kronecker_mul,Matrix.mul_one,k]


variable {z}

lemma conjugate (s : Sonde R b B) {x y} (hp : o.cut E ∈ P.cuts)
    (hx : OpenOn R B P (pack w z o.x).keys) (hy : OpenOn R B P (pack w z o.y).keys)
    (v : s.sense.Vote (P.on s) x y (c.flyWith z.word s.i))
    (t : s.sense.Vote (P.on s) x y (.id (loadDry w z s.i))) :
    v.hom ≫ ((hy s).washIso (packWash w z o.y s.i) y).hom =
      ((hx s).washIso (packWash w z o.x s.i) x).hom ≫ t.hom := by
  have h := s.sense.accurate_arch_edge (hx.union hy s) ⟨0,o.restr hp s⟩
    (.inl (by rw [pack_keys]; exact .inl rfl)) (.inr (by rw [pack_keys]; exact .inl rfl))
    (o.wf (E:=E) s.i s.p).wf
  have X := (hx s).speaks (packWash w z o.x s.i).hom x
  have Y := (hy s).speaks (packWash w z o.y s.i).hom y
  refine ((v.speaks ?_).comp (Y.mono ?_)).eq
    ((X.mono ?_).comp (t.speaks (by simp))) h ?_
  · intro k hk
    rcases c.single_flyWith s.i k hk with rfl|h
    · exact .inl (.inl rfl)
    · exact .inr h
  · exact fun _ hk => .inl (hk.mono Set.subset_union_right)
  · exact fun _ hk => .inl (hk.mono Set.subset_union_left)
  · intro g hg
    simp only [WOp.testMat,← Matrix.map_mul,WOp.mat_id,Matrix.one_mul,c.packed z s.i _ _ hg]


lemma washed {x y} (hp : o.cut E ∈ P.cuts)
    (hx : OpenOn R B P (pack w z o.x).keys) (hy : OpenOn R B P (pack w z o.y).keys)
    (v : Vote R B P x y (c.flyWith z.word))
    (t : Step R B x P y P) :
    v.arrow ≫ (hy.iso (packWash w z o.y) y).hom =
      (hx.iso (packWash w z o.x) x).hom ≫ t.arrow (loadDry w z) := by
  have u : Vote R B P x y (fun i => .id (loadDry w z i)) := .id t.le
  rw [← u.arrow_id t.le]
  funext s
  have h := congrArg (sections I _).map
    (c.conjugate s hp hx hy (v.on s) (u.on s))
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

lemma clears (hp : Chamber o.set P) : P.Clears c.fee :=
  hp.armed.clears_finite hp.safe o.x_mem _ c.apart

lemma fastPanel (hp : o.cut E ∈ P.cuts) (cell : Chamber o.set P)
    (s : Sonde R b B)
    (h : Allowed s.sense (P.on s) ((plate s).lin c.fee.val) (c.flyWith a s.i)) :
    h.sat.IsInvertible := by
  let z := Yarn.bare a
  have mk {j} (hj : j ∈ o.set) : OpenOn R B P (pack w z j).keys :=
    (cell.armed.openOn R B).mono (by rw [pack_keys]; simpa [z])
  have t : Allowed s.sense (P.on s) ((plate s).lin c.fee.val) (.id (loadDry w z s.i)) :=
    allowed_id (map_nonneg _ c.fee.2)
  refine Sat.IsInvertible.of_app₀ fun x => ?_
  have : IsIso (t.vote (x:=x) le_rfl).hom := ((c.clears cell).fast s t).app₀ x
  have e := c.conjugate s hp (mk o.x_mem) (mk o.y_mem) (h.vote (x:=x) le_rfl)
    (t.vote le_rfl)
  suffices IsIso (h.vote (x:=x) le_rfl).hom from this
  exact (isIso_comp_right_iff _ _).mp ((congrArg IsIso e).mpr (by infer_instance))

lemma quick (s : Sonde R b B) :
    Quick o s.sense ((o.panel E).on s) ((plate s).lin c.fee.val) (c.flyWith a s.i) := by
  refine ⟨c.allowed (by simp [Ends.panel]) s, fun j hj => Allowed.fast_sonde (fun t => ?_)⟩
  have cell : Chamber o.set ((o.panel E).cons (archMark j t)) :=
    ⟨o.safe_arch hj E t,o.armed hj E t⟩
  rw [archMark_eq] at cell
  exact ⟨_,by simp,c.fastPanel (by simp [Ends.panel]) cell s _⟩



lemma slick (h : c.Light) : Slick b o E c.fee :=
  .finite o.x_mem _ c.apart (h.trans (le_mul_of_one_le_left E.ε_nonneg (by norm_num)))

end Courier

omit [Finite I] [LinearOrder I] in
lemma Brush.single [Finite I] [LinearOrder I]
    {k : WKey I} {u v : Wrd I} (f : Brush ∅ u v) :
    f.op.Single k :=
  fun j hj => .inl ((f.keys j hj).resolve_right (by simp))

lemma Vote.eq_edge {v : α → Wrd I} {f g : ∀ i, WOp (a i) (v i)}
    {x y} (hf : Vote R B P x y f) (hg : Vote R B P x y g)
    (hp : o.cut E ∈ P.cuts)
    (sf : ∀ i, (f i).Single (o.key E i))
    (sg : ∀ i, (g i).Single (o.key E i))
    (mat : ∀ i p h, (f i).mat p h = (g i).mat p h) :
    hf.arrow = hg.arrow := by
  have h : Accurate (R:=R) (B:=B) P (fun s => (o.key E s.i).zone.Fits)
      (fun s => (o.key E s.i).zone.Labels) := fun s =>
    s.sense.accurate_zone ((WKey.wfAt_zone ..).mpr (o.wf s.i s.p))
      (by rw [WKey.scuts_zone]; exact o.restr hp s)
  exact (hf.evidence (fun _ => (sf _).fits (WZone.fits_zone _))).eq
    (hg.evidence (fun _ => (sg _).fits (WZone.fits_zone _))) h (fun _ _ _ => mat ..)


omit [Finite I] [LinearOrder I] in
lemma margin_loadOn [Finite I] [LinearOrder I]
    (w : α → Wrd Unit) (a : α → Wrd I)
    (j : I) (i : α) (k) (u : I) :
    (loadOn w a j i).margin k u =
      (if u = j then (w i).margin k () else 0) + (a i).margin k u := by
  rw [loadOn, WW.margin_mul]
  congr 1
  split_ifs with h
  · rw [h]
    exact WW.margin_reaxis _ _ () (place j).injective
  · apply WW.margin_of_notMem
    simp [post,Ne.symm h]

omit [R.World] in
lemma transfer_loadOn [R.World] {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {B : α → AxBlock ℝ I}
    (o : Ends I) (w : α → Wrd Unit) (a : α → Wrd I)
    (s : Sonde R b B) (r : Rates) :
    Transfer o.x o.y (price s.sense r (loadOn w a o.x s.i))
      (price s.sense r (loadOn w a o.y s.i)) := by
  refine ⟨rfl,fun j hj => ?_,?_⟩
  · simp at hj
    simp [-WW.margin_mul,price,safe,margin_loadOn w a o.x s.i,margin_loadOn w a o.y s.i,hj.1,hj.2]
  · simp [-WW.margin_mul,price,margin_loadOn w a o.x s.i,margin_loadOn w a o.y s.i,o.ne,o.ne.symm]
    ring

lemma Courier.propel {E : Edge b.bump.u} {w}
    (c : Courier w o E) (h : c.Light) (a) (B : Net.Walls α I) :
    Propel o E R B (o.panel E) (c.flyWith a) c.fee.val :=
  ⟨(c.slick h).fee,transfer_loadOn o w a,c.quick⟩



namespace Courier

variable (c : Courier w o E) {x y : OTb b I}
    (top : x+c.fee.val=y) (cell : Chamber o.set P)

include top in
lemma step : Step R B x P y P :=
  .inc (by rw [← top]; exact le_add_of_nonneg_right c.fee.2)

include top cell

lemma iso_fee (t : Step R B x P y P) : IsIso (t.arrow a) :=
  (c.clears cell).iso_arrow t top.symm

lemma iso_fly (hp : o.cut E ∈ P.cuts)
    (v : Vote R B P x y (c.flyWith a)) :
    IsIso v.arrow := by
  let z := Yarn.bare a
  have mk {j} (hj : j ∈ o.set) : OpenOn R B P (pack w z j).keys :=
    (cell.armed.openOn R B).mono (by rw [pack_keys]; simpa [z])
  let t : Step R B x P y P := c.step top
  have : IsIso (t.arrow (loadDry w z)) := c.iso_fee top cell t
  have e := c.washed hp (mk o.x_mem) (mk o.y_mem) v t
  exact (isIso_comp_right_iff _ _).mp ((congrArg IsIso e).mpr (by infer_instance))

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {z : Yarn α I}

lemma lsm_fee (k : Tuned C b B z) (ch : Chamber z.keys P)
    (t : Step R B x P y P) :
    (k.rig ch x).LSM (k.rig ch y) (t.arrow z.word) :=
  ((c.clears cell).wash_lIso C t top.symm (ch.armed.openOn R B) z.wash (k.slot ch)).lsm


lemma lsm_fly (hp : o.cut E ∈ P.cuts)
    (kx : Tuned C b B (pack w z o.x)) (ky : Tuned C b B (pack w z o.y))
    (cx : Chamber (pack w z o.x).keys P) (cy : Chamber (pack w z o.y).keys P)
    (v : Vote R B P x y (c.flyWith z.word)) :
    (kx.rig cx x).LSM (ky.rig cy y) v.arrow := by
  let t : Step R B x P y P := c.step top
  have slot : (C.station b B).Slot P.cuts (loadDry w z) := kx.slot cx
  have hx := cx.armed.openOn R B
  have hy := cy.armed.openOn R B
  exact without_expected_type ((c.clears cell).lIso C t top.symm slot).lsm.of_conjugate
    (hx.lIso_washRig (packWash w z o.x) slot x)
    (hy.lIso_washRig (packWash w z o.y) slot y)
    (c.washed hp hx hy v t)

omit cell

variable {Q : Panel b I} (armed : Chamber o.set Q)
    (sub : P.cuts ⊆ Q.cuts)

include armed

lemma clear_fee (k : Tuned C b B z) (ch : Chamber z.keys Q)
    (t : Step R B x P y P) :
    (k.paint ⟨_,ch,sub⟩ x).Clear (k.paint ⟨_,ch,sub⟩ y) (t.arrow z.word) :=
  ⟨_,c.lsm_fee top armed k ch (c.step top),k.covers (p:=⟨_,ch,sub⟩) (q:=⟨_,ch,sub⟩) t (c.step top)⟩


lemma clear_fly (hp : o.cut E ∈ P.cuts)
    (kx : Tuned C b B (pack w z o.x)) (ky : Tuned C b B (pack w z o.y))
    (cx : Chamber (pack w z o.x).keys Q) (cy : Chamber (pack w z o.y).keys Q)
    (v : Vote R B P x y (c.flyWith z.word)) :
    (kx.paint ⟨_,cx,sub⟩ x).Clear (ky.paint ⟨_,cy,sub⟩ y) v.arrow :=
  let u : Vote R B Q x y (c.flyWith z.word) := c.vote (sub hp) top.le
  ⟨_,c.lsm_fly top armed (sub hp) kx ky cx cy u,v.step u (.sub sub) (.sub sub)⟩

end Courier
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
