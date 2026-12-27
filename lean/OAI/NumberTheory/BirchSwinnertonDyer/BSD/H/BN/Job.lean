module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Installing masks in physical worlds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}
variable {I : Type} [Fintype I]

private lemma rename_vec {L : Type} {f : Row → Row} {x : Vec K L}
    (h : ∀ r ∈ Signal.vars x, f r = r) : Signal.rename f x = x := by
  funext l
  rw [Signal.rename_apply]
  exact MvPolynomial.hom_congr_vars (f₁ := (MvPolynomial.rename f).toRingHom)
    (f₂ := RingHom.id _) (p₁ := x l)
    (by ext c; simp) (fun i hi _ => by simp [h i ⟨l,hi⟩]) rfl

private lemma rename_tape {L : Type} {f : Row → Row} {s : Tape K L}
    (h : ∀ r ∈ Bose.vars s, f r = r) : Bose.rename f s = s := by
  refine Eq.trans ?_ (List.map_id s)
  apply List.map_congr_left
  intro a m
  exact Prod.ext (rename_vec fun r mr => h r ⟨_,m,mr⟩) rfl

lemma fresh_rows (u : I → Pair Point) {S : Set Row} (f : S.Finite) :
    ∃ r : I → Row, Function.Injective r ∧ (∀ i, loc (r i) = u i) ∧
      Disjoint S (Set.range r) := by
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat I
  let e := Set.Infinite.natEmbedding _ (f.image Prod.snd).infinite_compl
  refine ⟨fun i => (u i,e (n i)),fun _ _ h =>
    hn (e.injective (Subtype.ext (congrArg Prod.snd h))),fun _ => rfl,?_⟩
  rw [Set.disjoint_left]
  rintro _ m ⟨i,rfl⟩
  exact (e (n i)).property ⟨_,m,rfl⟩

structure Job (v : View K z) (I : Type) where
  c : ι → Base
  P : Page
  M : ι → Mask Plane I
  x : Run v

namespace Job

variable (j : Job v I)

def base (i : ι) : ℝ := (j.M i).base (z.t i)

def taps (u : ι → I → Row) : World v :=
  ⟨fun i => (j.M i).taps (place j.c j.P i) (u i) (j.x i)⟩

def proper : Prop := ∀ᶠ i in z.ul, (j.M i).Proper

structure Fresh (w : World v) (u : I → Row) (i : ι) : Prop where
  inj : Function.Injective u
  loc (k) : BN.loc (u k) = (j.M i).loc (place j.c j.P i) k
  dis : Disjoint (Set.range u) (w.vars i)
  dis_x : Disjoint (Set.range u) (Signal.vars (j.x i))

def Fits (w : World v) (u : ι → I → Row) : Prop :=
  ∀ᶠ i in z.ul, j.Fresh w (u i) i

def Upper (w : World v) (d : ℝ) : Prop :=
  ∀ u, j.Fits w u → Toll w (j.taps u) j.base d

lemma exists_fits (w : World v) {S : ι → Set Row} (f : ∀ i, (S i).Finite) :
    ∃ u, j.Fits w u ∧ ∀ i, Disjoint (S i) (Set.range (u i)) := by
  choose u inj loc dis using fun i =>
    fresh_rows ((j.M i).loc (place j.c j.P i))
      (((f i).union (w.finite i)).union (Signal.finite_vars (j.x i)))
  simp only [Set.disjoint_union_left] at dis
  exact ⟨u,.of_forall fun i => ⟨inj i,loc i,(dis i).1.2.symm,(dis i).2.symm⟩,
    fun i => (dis i).1.1⟩

lemma any_fits (w : World v) : ∃ u, j.Fits w u := by
  obtain ⟨u,h,_⟩ := j.exists_fits w (fun _ => Set.finite_empty)
  exact ⟨u,h⟩

lemma vars_taps (u) (i) :
    (j.taps u).vars i ⊆ Set.range (u i) ∪ Signal.vars (j.x i) :=
  Mask.vars_taps _ _ _ _

variable {j} {u s : ι → I → Row} {d : ℝ}

omit [Fintype I] in
lemma Fits.mono (h : j.Fits w u) (l : r ≤ w) : j.Fits r u := by
  filter_upwards [h,World.le.mp l] with i hi li
  refine { hi with dis := hi.dis.mono_right ?_ }
  rintro _ ⟨a,m,x⟩
  exact ⟨_,li m,x⟩

lemma Fresh.factor_eq {i} (h : j.Fresh w (u i) i) (k : j.Fresh w (s i) i) :
    (j.taps u ++ w).factor i = (j.taps s ++ w).factor i := by
  let f := Function.extend (u i) (s i) id
  let g := Function.extend (s i) (u i) id
  let S := Signal.vars (j.x i) ∪ w.vars i
  have ff (t) : f (u i t) = s i t := h.inj.extend_apply _ _ _
  have gg (t) : g (s i t) = u i t := k.inj.extend_apply _ _ _
  have fs r (m : r ∈ S) : f r = r :=
    Function.extend_apply' _ _ _ (Set.disjoint_right.mp (h.dis_x.union_right h.dis) m)
  have gs r (m : r ∈ S) : g r = r :=
    Function.extend_apply' _ _ _ (Set.disjoint_right.mp (k.dis_x.union_right k.dis) m)
  have sub : (j.taps u ++ w).vars i ⊆ Set.range (u i) ∪ S := by
    rw [append_vars]
    rw [show S = _ from rfl, ← Set.union_assoc]
    exact Set.union_subset_union (j.vars_taps ..) (Set.Subset.refl _)
  have inv : Set.LeftInvOn g f ((j.taps u ++ w).vars i) := by
    intro r m
    rcases sub m with ⟨t,rfl⟩ | n
    · rw [ff,gg]
    · rw [fs _ n,gs _ n]
  have lc r (m : r ∈ (j.taps u ++ w).vars i) : BN.loc (f r) = BN.loc r := by
    rcases sub m with ⟨t,rfl⟩ | n
    · rw [ff,k.loc,h.loc]
    · rw [fs _ n]
  have ren : Bose.rename f ((j.taps u ++ w).t i) = (j.taps s ++ w).t i := by
    rw [append_t,append_t,Bose.rename,List.map_append]
    change Bose.rename f ((j.M i).taps _ _ _) ++ Bose.rename f _ = _
    rw [Mask.rename_taps,rename_vec (fun _ m => fs _ (Or.inl m)),
      rename_tape (fun _ m => fs _ (Or.inr m)),show (fun t => f (u i t)) = s i by exact funext ff]
    rfl
  exact (Bose.fac_rename _ _ inv.injOn lc).symm.trans (congrArg (Bose.fac _ _) ren)

lemma Fits.upper (h : j.Fits w u) (k : Toll w (j.taps u) j.base d) :
    j.Upper w d := by
  intro s fit
  refine Cap.congr k ?_ .rfl
  filter_upwards [h,fit] with i hi fi
  unfold price joint
  rw [hi.factor_eq fi]

lemma Fits.bill (h : j.Fits w u) (hp : j.proper) :
    Bill w (j.taps u) j.base := by
  apply Cap.of_le_base
  filter_upwards [h,hp,v.ok] with i hi hm ok
  have le : w.price i + ↑(j.base i) ≤ (j.taps u ++ w).price i :=
    Mask.le_price_taps ok.realizes (tpos _) (place_iso _ _ _) hm
      (v.s i).bg loc hi.inj hi.loc
      (fun _ => Set.disjoint_left.mp hi.dis ⟨_,rfl⟩)
      (fun _ => Set.disjoint_left.mp hi.dis_x ⟨_,rfl⟩)
  apply le_trans _ (add_le_add le le_rfl)
  rw [add_assoc,← EReal.coe_add,Pi.neg_apply,add_neg_cancel,EReal.coe_zero,add_zero]

lemma Fits.peel {S : ι → Set Row} (h : j.Fits w u) (hp : j.proper)
    (k : Toll w (j.taps u) j.base 0)
    (dis : ∀ᶠ i in z.ul, Disjoint (S i) (Set.range (u i))) :
    Peel S w (j.taps u ++ w) := by
  refine ⟨right,_,fun _ => Set.finite_range _,dis,fun t d _ _ hi => hi.peel k ?_⟩
  refine Fits.bill ?_ hp
  filter_upwards [h,d] with i hi di
  refine { hi with dis := ?_ }
  rw [append_vars]
  exact di.symm.union_right hi.dis

lemma Upper.peel (h : j.Upper r d)
    (p : Peel (fun i => Signal.vars (j.x i)) w r) : j.Upper w d := by
  obtain ⟨l,R,fin,dis,g⟩ := p
  obtain ⟨u,fit,fr⟩ := j.exists_fits r fin
  refine (fit.mono l).upper (g _ ?_ (h u fit))
  filter_upwards [dis] with i di
  exact ((fr i).symm.union_left di).mono_left (j.vars_taps ..)

lemma Upper.of_all_gt (h : ∀ d', d < d' → j.Upper w d') : j.Upper w d :=
  fun u fit => Cap.of_all_gt fun _ l => h _ l u fit

lemma upper_read {f g : Plane → ℝ} (hp : j.proper)
    (rd : Read w j.c j.P Set.univ j.x f)
    (hg : Integrable g Lam) (ng : ∀ᵐ q ∂volume, 0 ≤ g q)
    (l : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, (j.M i).profile q - g q ≤ f q) :
    j.Upper w (∫ q, g q ∂Lam) := by
  obtain ⟨s,hs,e,he,h⟩ := rd.spend hg ng l
  obtain ⟨u,fit⟩ := j.any_fits (s ++ w)
  refine (fit.mono right).upper (Toll.drop ?_ hs.toll)
  apply Cap.of_limit he.tendsto
  filter_upwards [fit,hp,h,he.integrable,v.ok] with i hi hm h ig ok
  rw [EReal.coe_add,← add_assoc]
  exact Mask.price_taps_le ok.realizes (tpos _) (place_iso _ _ _) hm
    (v.s i).bg loc hi.inj hi.loc
    (fun _ => Set.disjoint_left.mp hi.dis ⟨_,rfl⟩)
    (fun _ => Set.disjoint_left.mp hi.dis_x ⟨_,rfl⟩) ig h

lemma upper_low {b : ℝ} (hp : j.proper)
    (ch : Cheap w (locs j.c) b j.x) (l : ∀ᶠ i in z.ul, ∀ q, (j.M i).profile q ≤ b) :
    j.Upper w 0 := by
  simpa using upper_read hp ch.flat (integrable_zero ..) (by simp)
    (by filter_upwards [l] with i l; simp [l])

lemma read {f : Plane → ℝ} {S : Set Plane} (t : j.taps u ≤ w)
    (h : ∀ᶠ i in z.ul, ∀ k, loc (u i k) = (j.M i).loc (place j.c j.P i) k)
    (l : ∀ᶠ i in z.ul, ∀ q ∈ S, f q ≤ (j.M i).profile q) :
    Read w j.c j.P S j.x f := by
  let r : World v := ⟨fun i =>
    Finset.univ.toList.map fun k => (Signal.X (u i k),loc (u i k))⟩
  have hr : Free w r := by
    intro s _
    apply Cap.of_le
    exact .of_forall fun i => Shot.batch (σ := v.s i) (by
      intro _ m _ _
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact le_of_eq (Bose.price_row ..))
  refine Read.of_free ((Free.of_le t).append hr) ?_
  filter_upwards [h,l] with i h l
  refine .of_forall fun q m => Mask.read _ _ (u i) _ _
    (List.subset_append_left ..) (fun k => List.mem_append_right _ ?_) q (l q m)
  rw [← h]
  exact List.mem_map.mpr ⟨_,by simp,rfl⟩

end Job

variable {U : Cell} {S : ι → Set Row} {P : Page} {c : ι → Base}

namespace Splitter

def job (sp : Splitter U) (c : ι → Base) (P : Page) (x : Run v) : Job v Unit :=
  ⟨c,P,fun i => sp.m (z.t i),x⟩

variable (sp : Splitter U)

lemma proper_job : (sp.job c P x).proper :=
  .of_forall fun _ => sp.proper _

lemma upper (b : Bounded w c x) : (sp.job c P x).Upper w 0 := by
  obtain ⟨a,h⟩ := b.cheap
  refine Job.upper_low sp.proper_job h ?_
  filter_upwards [z.grow.eventually (eventually_ge_atTop (-a))] with i l q
  exact (sp.low (z.t i) q).trans (neg_le.mp l)

include sp in
lemma split (f : ∀ i, (S i).Finite) (b : Bounded w c x) :
    ∃ r y, Peel S w r ∧ Piece r c P U x y := by
  let j := sp.job c P x
  obtain ⟨u,h,d⟩ := j.exists_fits w f
  refine ⟨_,_,h.peel sp.proper_job (sp.upper b u h) (.of_forall d),
    sp.piece u (Filter.Eventually.mono h fun _ hi => hi.loc) (.of_forall fun _ => List.subset_append_left ..)⟩

end Splitter

lemma split (P : Page) (U : Cell) (f : ∀ i, (S i).Finite) (b : Bounded w c x) :
    ∃ r y, Peel S w r ∧ Piece r c P U x y := by
  induction U using Cell.induction_on with
  | top => exact ⟨_,_,.refl,.top⟩
  | inf_cut U d _ h ih =>
    obtain ⟨r,y,l,p⟩ := ih
    obtain ⟨sp⟩ := splitter d h
    obtain ⟨s,u,k,g⟩ := sp.split (P := P) f (p.part.bounded (b.mono l.le))
    exact ⟨s,u,l.trans k,(p.mono k.le).inf g⟩

end BSD.H.BN

/-! ## Germ envelope bound -/
namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}
variable {c : ι → Base} {P : Page}
  {U : Cell} {a b : ℝ} {f g H : Plane → ℝ}

def Window (w : World v) (c : ι → Base) (P : Page) (x : Run v)
    (U : Cell) (b : ℝ) : Prop :=
  ∀ ⦃r⦄, w ≤ r → ∃ s, Peel (fun i => Signal.vars (x i)) r s ∧
    Read s c P U x (fun _ => b)

lemma window_of_piece (bx : Bounded w c x) (l : b < a)
    (high : ∀ r y, w ≤ r → Piece r c P U x y → Val r c a y) :
    Window w c P x U b := by
  intro r le
  obtain ⟨s,y,p,g⟩ := split P U (fun i => Signal.finite_vars (x i)) (bx.mono le)
  exact ⟨s,p,g.part.to_read (high s y (le.trans p.le) g b l)⟩

def OpenAt (w : World v) (c : ι → Base) (P : Page) (x : Run v) (q : Plane) (b : ℝ) : Prop :=
  ∀ a < b, ∃ U : Cell, q ∈ U ∧ Window w c P x U a

def Payable (w : World v) (c : ι → Base) (P : Page) (x : Run v)
    (f H : Plane → ℝ) : Prop :=
  ∃ r, Peel (fun i => Signal.vars (x i)) w r ∧
    Read r c P Set.univ x (fun q => f q - H q)

lemma Read.payable (rd : Read w c P Set.univ x (fun q => f q - H q)) :
    Payable w c P x f H :=
  ⟨_,.refl,rd⟩

private lemma refine_cost (mf : Measurable f) (m : Measurable H) (n : ∀ q, 0 ≤ H q)
    (p : Payable w c P x f H)
    {J : Type} {U : J → Cell} {b : J → ℝ} (h : ∀ j, Window w c P x (U j) (b j))
    (t : Finset J) :
    ∃ g : Plane → ℝ, Measurable g ∧ (∀ q, 0 ≤ g q) ∧ g ≤ H ∧
      (∀ j ∈ t, ∀ q ∈ U j, g q ≤ max (f q - b j) 0) ∧ Payable w c P x f g := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_,m,n,le_rfl,by simp,p⟩
  | @insert j t _ ih =>
    obtain ⟨g,mg,ng,lg,kg,r,pr,rd⟩ := ih
    let k := (U j : Set Plane).piecewise (fun q => min (g q) (max (f q - b j) 0)) g
    have le : k ≤ g := by
      intro q
      simp only [k,Set.piecewise]
      split
      · exact min_le_left ..
      · exact le_rfl
    refine ⟨k,?_,?_,le.trans lg,?_,?_⟩
    · exact Measurable.piecewise (U j).measurableSet (mg.min ((mf.sub_const _).max measurable_const)) mg
    · intro q; simp only [k,Set.piecewise]; split
      · exact le_min (ng _) (le_max_right ..)
      · exact ng q
    · simp only [Finset.mem_insert,forall_eq_or_imp]
      exact ⟨fun q m => by unfold k; rw [Set.piecewise_eq_of_mem _ _ _ m]; exact min_le_right ..,
        fun i m q u => (le q).trans (kg i m q u)⟩
    · obtain ⟨s,ps,h⟩ := h j pr.le
      refine ⟨_,pr.trans ps,(rd.mono ps.le).glue h (.of_forall fun q _ => ?_)⟩
      simp only [k,Set.piecewise]
      split
      · rcases le_total (g q) (max (f q - b j) 0) with l|l
        · exact Or.inl ⟨trivial,by rw [min_eq_left l]⟩
        · exact Or.inr ⟨by assumption,by
            rw [min_eq_right l]
            linarith [le_max_left (f q - b j) 0]⟩
      · exact Or.inl ⟨trivial,le_rfl⟩

/-- To estimate a charge to within `∫g`, the starting point is any integrable payable
bound `H`; then one needs germ information only on the region where `g < H`. -/
structure Envelope (w : World v) (c : ι → Base) (P : Page) (x : Run v)
    (f H g : Plane → ℝ) : Prop where
  mf : Measurable f
  base : Payable w c P x f H
  m : Measurable H
  nn : ∀ q, 0 ≤ H q
  iH : Integrable H Lam
  ig : Integrable g Lam
  bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
    (g q < H q → OpenAt w c P x q (f q - g q))

lemma Envelope.payable (e : Envelope w c P x f H g)
    {d : ℝ} (hd : (∫ q, g q ∂Lam) < d) :
    ∃ k : Plane → ℝ, Payable w c P x f k ∧ (∀ q, 0 ≤ k q) ∧
      Integrable k Lam ∧ (∫ q, k q ∂Lam) ≤ d := by
  let J := {jb : Cell × ℝ // Window w c P x jb.1 jb.2}
  let U (j : J) := j.1.1
  let b (j : J) := j.1.2
  let s j := (U j : Set Plane) ×ˢ Set.Iio (b j)
  obtain ⟨T,hT,cov⟩ := TopologicalSpace.isOpen_iUnion_countable s
    fun j => (U j).isOpen.prod isOpen_Iio
  have := hT.to_subtype
  choose k mk nk lk kk pk using refine_cost e.mf e.m e.nn e.base
    (J := T) (U := fun j => U j) (b := fun j => b j) (fun j => j.val.property)
  have ik t : Integrable (k t) Lam :=
    e.iH.mono' (mk t).aestronglyMeasurable (.of_forall fun q => by
      rw [Real.norm_of_nonneg (nk _ _)]; exact lk t q)
  have lim : Tendsto (fun t => ∫ q, max (g q) (k t q) ∂Lam)
      atTop (𝓝 (∫ q, g q ∂Lam)) := by
    apply tendsto_integral_filter_of_dominated_convergence (g ⊔ H)
      (.of_forall fun t => (e.ig.sup (ik t)).aestronglyMeasurable)
      _ (e.ig.sup e.iH)
    · filter_upwards [e.bound] with q h
      refine tendsto_order.2 ⟨fun a la => .of_forall fun _ => la.trans_le (le_max_left ..),
        fun a la => ?_⟩
      rcases le_or_gt (H q) (g q) with l | l
      · exact .of_forall fun t => max_lt la (((lk t q).trans l).trans_lt la)
      have mem : (q,f q - a) ∈ ⋃ j, s j := by
        obtain ⟨b,l₁,l₂⟩ := exists_between (show f q - a < f q - g q by linarith)
        obtain ⟨C,m,w⟩ := h.2 l b l₂
        exact Set.mem_iUnion.mpr ⟨⟨(C,b),w⟩,m,l₁⟩
      rw [← cov,Set.mem_iUnion₂] at mem
      obtain ⟨j,mj,u,l⟩ := mem
      change f q - a < b j at l
      filter_upwards [eventually_finset_mem_atTop (⟨j,mj⟩ : T)] with t mt
      exact max_lt la ((kk t _ mt q u).trans_lt
        (max_lt (show f q - b j < a by linarith) (lt_of_le_of_lt h.1 la)))
    · exact .of_forall fun t => .of_forall fun q => by
        change ‖max (g q) (k t q)‖ ≤ _
        rw [Real.norm_of_nonneg ((nk t q).trans (le_max_right ..))]
        exact max_le_max le_rfl (lk t q)
  obtain ⟨t,l⟩ := (lim.eventually_le_const hd).exists
  exact ⟨_,pk t,nk t,ik t,le_trans (integral_mono (ik t) (e.ig.sup (ik t))
    (fun _ => le_max_right ..)) l⟩

lemma Envelope.toll (e : Envelope w c P x (fun _ => b) H g) :
    Toll w (tap x fun i => (locs c i,b)) 0 (∫ q, g q ∂Lam) := by
  apply Cap.of_all_gt
  intro d hd
  obtain ⟨k,⟨_,p,h⟩,n,i,l⟩ := e.payable hd
  exact p.tap ((h.flat_toll i (.of_forall n)).weaken l)

variable {I : Type} [Fintype I] {j : Job v I}

lemma Envelope.upper (e : Envelope w j.c j.P j.x f H g) (hp : j.proper)
    (bound : ∀ᶠ i in z.ul, ∀ q, (j.M i).profile q ≤ f q) :
    j.Upper w (∫ q, g q ∂Lam) := by
  apply Job.Upper.of_all_gt
  intro d hd
  obtain ⟨k,⟨_,p,h⟩,n,i,l⟩ := e.payable hd
  have u := Job.upper_read hp h i (.of_forall n) (bound.mono fun _ h =>
    .of_forall fun q => sub_le_sub (h q) le_rfl)
  exact fun r fit => (u.peel p r fit).weaken l

lemma Job.upper_germ (hp : j.proper) (mf : Measurable f)
    (bound : ∀ᶠ i in z.ul, ∀ q, (j.M i).profile q ≤ f q)
    (ch : Cheap w (locs j.c) b j.x)
    (finite : Integrable (fun q => max (f q - b) 0) Lam)
    (ig : Integrable g Lam)
    (high : ∀ᵐ q ∂Lam, 0 ≤ g q ∧ OpenAt w j.c j.P j.x q (f q - g q)) :
    j.Upper w (∫ q, g q ∂Lam) := by
  refine Envelope.upper ⟨mf,?_,(mf.sub_const b).max measurable_const,
    fun _ => le_max_right ..,finite,ig,high.mono fun _ h => ⟨h.1,fun _ => h.2⟩⟩ hp bound
  exact (ch.flat.weaken (fun q _ => by linarith [le_max_left (f q - b) 0])).payable

lemma Patch.toll_germ (p : Part w c P U x y) (bx : Bounded w c x)
    (away : 0 ∉ U) (ig : Integrable g Lam)
    (high : ∀ᵐ q ∂Lam, 0 ≤ g q ∧ (q ∈ U → OpenAt w c P y q (b - g q))) :
    Toll w (tap y fun i => (locs c i,b)) 0 (∫ q, g q ∂Lam) := by
  obtain ⟨a,h⟩ := bx.cheap
  let H := (U : Set Plane).indicator fun _ => max (b-a) 0
  have i : Integrable H Lam :=
    (integrable_indicator_iff U.measurableSet).mpr
      (integrableOn_const (Lam_finite (Cell.eventually_notMem away)).ne)
  have n q : 0 ≤ H q := Set.indicator_nonneg (fun _ _ => le_max_right ..) _
  refine Envelope.toll (P := P) (H := H) ⟨measurable_const,?_,measurable_const.indicator U.measurableSet,
    n,i,ig,?_⟩
  · exact (p.read (h.flat.weaken (fun q m => by
      unfold H; rw [Set.indicator_of_mem m]; linarith [le_max_left (b-a) 0]))
      (fun q => sub_le_self _ (n q))).payable
  · filter_upwards [high] with q h
    exact ⟨h.1,fun lt => h.2 (by
      by_contra m; exact lt.not_ge (by simpa [H,m] using h.1))⟩

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
