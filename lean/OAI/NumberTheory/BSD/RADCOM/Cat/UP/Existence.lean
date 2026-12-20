module
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Seed
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FitsCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Charge
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPullback
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Service

/-!
# Existence of rank ultraproducts
-/

noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Build

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {x y : Obj U C}
variable {D : Sheet} {F : (seed U C).Display D} (s : F.Simulation)

open Builder Classical

/-! ## External cuts -/

def Presents (F : (seed U C).Display D) (A : CutFam C) (a : D.Cut) : Prop :=
  ∀ x, a ⊓ (F.obj x).full = F.cut (piece x A)

include s in
theorem unique {a b} (h : Presents F A a) (k : Presents F A b) : a = b :=
  Cut.eq_of_inf_full_eq fun z => by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    rw [h x,k x]

theorem ae_ne (e : x ≠ y) : ∀ᶠ i in (U : Filter _), x.rep i ≠ y.rep i :=
  U.eventually_not.mpr (fun t => e (Obj.ext t))

include s in
theorem presents_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Presents F A (F.cut (piece x A)) := by
  intro y
  by_cases e : x = y
  · subst y
    exact inf_eq_left.mpr (F.cut_full _)
  have z : piece y A = ⊥ := by
    rw [← piece_clip]
    exact piece_congr y (B := ⊥)
      ((h.and (ae_ne e)).mono fun _ t => Cut.inf_full_ne t.1 t.2)
  rw [z,F.cut_bot]
  exact Cut.inf_full_ne (F.cut_full _) (s.obj_bij.1.ne e)

theorem Presents.sup {a b} (h : Presents F A a) (k : Presents F B b) :
    Presents F (A ⊔ B) (a ⊔ b) := by
  intro x
  rw [Cut.sup_inf_full_distrib,h x,k x,piece_sup,F.cut_sup]

include s

theorem exists_pres (ha : FitsCut U A) : ∃ a, Presents F A a := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    refine ⟨_,presents_one s (x := obj hx) ?_⟩
    filter_upwards [rep_obj hx,h] with i e p
    rwa [e]
  | sup _ _ _ _ p q =>
    obtain ⟨_,h⟩ := p
    obtain ⟨_,k⟩ := q
    exact ⟨_,h.sup k⟩

def image (A : CutFam C) : D.Cut :=
  if ha : FitsCut U A then (exists_pres s ha).choose else ⊥

theorem presents (ha : FitsCut U A) : Presents F A (image s A) := by
  rw [image,dite_eq_left ha]; exact (exists_pres s ha).choose_spec

theorem image_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) : image s A = image s B := by
  by_cases ha : FitsCut U A
  · refine unique s (presents s ha) (fun x => ?_)
    rw [presents s (ha.congr h) x,piece_congr x h]
  · have hb : ¬FitsCut U B := fun k => ha (k.congr (h.mono fun _ => Eq.symm))
    rw [image,image,dite_eq_right ha,dite_eq_right hb]

theorem image_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    image s A = F.cut (piece x A) :=
  unique s (presents s (x.fits.cut h)) (presents_one s h)

theorem image_sup (ha : FitsCut U A) (hb : FitsCut U B) :
    image s (A ⊔ B) = image s A ⊔ image s B :=
  unique s (presents s (ha.sup hb)) ((presents s ha).sup (presents s hb))

theorem image_ind (a : D.Cut) : ∃ A, FitsCut U A ∧ image s A = a := by
  induction a using Cut.induction_sup with
  | single z a ha =>
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨b,rfl⟩ := s.cut_surj ha
    obtain ⟨A,h,rfl⟩ := piece_on x b
    exact ⟨A,x.fits.cut h,image_one s h⟩
  | sup _ _ p q =>
    obtain ⟨A,h,rfl⟩ := p
    obtain ⟨B,k,rfl⟩ := q
    exact ⟨_,h.sup k,image_sup s h k⟩

theorem spans (ha : FitsCut U A) :
    ∃ S : Finset (Obj U C),
      (∀ᶠ i in (U : Filter _), (A i).support ⊆ S.image (fun x => x.rep i)) ∧
      (image s A).support ⊆ S.image F.obj := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    have h' : ∀ᶠ i in (U : Filter _), A i ≤ ((obj hx).rep i).full := by
      filter_upwards [rep_obj hx,h] with i e p
      rwa [e]
    refine ⟨{obj hx}, ?_, ?_⟩
    · filter_upwards [h'] with i p
      rw [Finset.image_singleton]
      exact Cut.support_singleton p
    · rw [Finset.image_singleton,image_one s h']
      exact Cut.support_singleton (F.cut_full _)
  | sup A B h k p q =>
    obtain ⟨S,a,c⟩ := p
    obtain ⟨T,b,d⟩ := q
    refine ⟨S ∪ T,?_,?_⟩
    · filter_upwards [a,b] with i u v
      rw [Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union u v
    · change (image s (A ⊔ B)).support ⊆ _
      rw [image_sup s h k,Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union c d

omit s in
theorem len_sum {E : Sheet} [E.Length] {α : Type*} {S : Finset α} {p : α → E.Ob}
    {a : E.Cut} (h : a.support ⊆ S.image p) (k : Set.InjOn p S) :
    len a = ∑ x ∈ S, len (a ⊓ (p x).full) :=
  ((Length.charge E).eq_sum_subset h).trans (Finset.sum_image k)

theorem image_len [D.Length] (h : ∀ x (a : Cell x), len (F.cut a) = value a)
    (ha : FitsCut U A) :
    Tendsto (fun i => len (A i)) U (𝓝 (len (image s A))) := by
  obtain ⟨S,g,e⟩ := spans s ha
  have t : ∀ᶠ i in (U : Filter _), ∀ x ∈ S, ∀ y ∈ S, x.rep i = y.rep i → x = y := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    by_cases e : x = y
    · exact .of_forall fun _ _ => e
    exact (ae_ne e).mono fun _ ne eq => (ne eq).elim
  rw [len_sum e s.obj_bij.1.injOn]
  have k (x : Obj U C) :
      Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U
        (𝓝 (len (image s A ⊓ (F.obj x).full))) := by
    rw [presents s ha x,h,value_piece]
    exact tendsto_v x A
  refine (tendsto_finsetSum S (fun x _ => k x)).congr' ?_
  filter_upwards [g,t] with i a b
  exact (len_sum a (fun x hx y hy => b x hx y hy)).symm

omit s

/-! ## Objects/arrows

Characterize fitted family images via the unique displaying label/wire.
-/

def label (U : Ultrafilter ι) (X : ∀ i, (C i).Ob) : Obj U C :=
  if hx : Fits U X then obj hx else 0

theorem rep_label (hx : Fits U X) :
    ∀ᶠ i in (U : Filter _), (label U X).rep i = X i := by
  rw [label,dite_eq_left hx]
  exact rep_obj hx

theorem label_eq (h : ∀ᶠ i in (U : Filter _), X i = x.rep i) : label U X = x :=
  Obj.ext ((rep_label (x.fits.congr (h.mono fun _ => Eq.symm))).and h |>.mono
    fun _ p => p.1.trans p.2)

theorem label_congr (h : ∀ᶠ i in (U : Filter _), X i = Y i) : label U X = label U Y := by
  by_cases hy : Fits U Y
  · exact label_eq ((h.and (rep_label hy)).mono fun _ p => p.1.trans p.2.symm)
  · have hx : ¬Fits U X := fun k => hy (k.congr h)
    rw [label,label,dite_eq_right hx,dite_eq_right hy]

theorem lab_host (hf : FitsArr U f) :
    ∀ᶠ i in (U : Filter _),
      f i :ₒ (label U (fun j => (f j).src)).rep i ⟶ (label U (fun j => (f j).tgt)).rep i := by
  filter_upwards [rep_label hf.src,rep_label hf.tgt] with i a b using ⟨a.symm,b.symm⟩

variable (F)

/-- Arrow limit. -/
def send (f : ∀ i, (C i).Arr) : D.Arr :=
  if hf : FitsArr U f then F.arr (wire (lab_host hf)) else
    (F.obj (label U (fun i => (f i).src))).zero (F.obj (label U (fun i => (f i).tgt)))

theorem send_on (f : ∀ i, (C i).Arr) :
    send F f :ₒ F.obj (label U (fun i => (f i).src)) ⟶ F.obj (label U (fun i => (f i).tgt)) := by
  unfold send
  split
  · exact F.arr_on _
  · exact ⟨rfl,rfl⟩

theorem wire_lift (hf : FitsArr U f) :
    ∃ (x y : Obj U C) (u : Wire x y),
      ∀ᶠ i in (U : Filter _), f i = u.rep i :=
  ⟨_,_,_,(rep_wire (lab_host hf)).mono fun _ => Eq.symm⟩

theorem send_eq (u : Wire x y)
    (e : ∀ᶠ i in (U : Filter _), f i = u.rep i) :
    send F f = F.arr u := by
  have h : ∀ᶠ i in (U : Filter _), f i :ₒ x.rep i ⟶ y.rep i :=
    (u.host.and e).mono fun _ p => p.2.symm ▸ p.1
  have hf := FitsArr.of_on x.fits y.fits h
  have a := label_eq (h.mono fun _ hi => hi.src)
  have b := label_eq (h.mono fun _ hi => hi.tgt)
  subst x y
  rw [send,dite_eq_left hf]
  exact congrArg F.arr (Wire.ext (((rep_wire h).and e).mono fun _ p => p.1.trans p.2))

theorem send_congr (e : ∀ᶠ i in (U : Filter _), f i = g i) :
    send F f = send F g := by
  by_cases hg : FitsArr U g
  · obtain ⟨_,_,u,h⟩ := wire_lift hg
    rw [send_eq F u h,send_eq F u ((e.and h).mono fun _ p => p.1.trans p.2)]
  · have hf : ¬FitsArr U f := fun k => hg (k.congr e)
    rw [send,send,dite_eq_right hg,dite_eq_right hf,label_congr (e.mono fun _ => congrArg Arr.src),
      label_congr (e.mono fun _ => congrArg Arr.tgt)]

variable {F}
open Sheet.Arr

include s

theorem send_comp (hg : FitsArr U g) (hf : FitsArr U f) :
    send F (fun i => g i ⊚ f i) = send F g ⊚ send F f := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F v q,send_eq F u p]
  by_cases e : z = y
  · subst z
    rw [← F.arr_comp]
    exact send_eq F (comp v u) (by
      filter_upwards [q,p,rep_comp v u] with i a b c
      rw [a,b,c])
  · rw [comp_of_ne (by rw [F.src_arr,F.tgt_arr]; exact s.obj_bij.1.ne e),
      F.src_arr,F.tgt_arr, ← F.arr_zero]
    apply send_eq
    filter_upwards [q,p,rep_zero x w,v.host,u.host,ae_ne e] with i a b c d h ne
    rw [a,b,c,comp_of_ne (by rwa [d.src,h.tgt]),h.src,d.tgt]

omit s in
theorem add_bad {E : Sheet} {x y z w : E.Ob} {a b : E.Arr}
    (ha : a :ₒ x ⟶ y) (hb : b :ₒ z ⟶ w) (h : z ≠ x ∨ y ≠ w) :
    a + b = a := by
  refine Arr.ext rfl rfl fun v => ?_
  change a v + a.tgt.id (b (a.src.id v)) = _
  cases h with
  | inl e => rw [b.apply_eq_zero_of_ne (by rwa [hb.src,ha.src]) (Ob.id_mem ..),map_zero,add_zero]
  | inr e => rw [Ob.id_apply_of_ne (by rwa [ha.tgt,hb.tgt]) (b.apply_mem _),add_zero]

theorem send_add (hf : FitsArr U f) (hg : FitsArr U g) :
    send F (fun i => f i + g i) = send F f + send F g := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F u p,send_eq F v q]
  by_cases e : z ≠ x ∨ y ≠ w
  · rw [add_bad (F.arr_on u) (F.arr_on v) (e.imp (s.obj_bij.1.ne) (s.obj_bij.1.ne))]
    have ne : ∀ᶠ i in (U : Filter _), z.rep i ≠ x.rep i ∨ y.rep i ≠ w.rep i :=
      e.elim (fun a => (ae_ne a).mono fun _ => Or.inl)
        (fun b => (ae_ne b).mono fun _ => Or.inr)
    apply send_eq
    filter_upwards [p,q,u.host,v.host,ne] with i a b c d k
    rw [a,b,add_bad c d k]
  · push Not at e
    obtain ⟨rfl,rfl⟩ := e
    rw [← F.arr_add]
    apply send_eq
    filter_upwards [p,q,rep_add u v] with i a b c
    rw [a,b,c]

theorem image_map (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).map (A i)) = (send F f).map (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.map t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ k => by rw [← k.tgt]; exact map_le_full ..
  rw [image_one s h,← push_piece,← map_inf_src,F.src_arr,presents s ha x]
  exact F.cut_map ..

theorem image_comap (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).comap (A i)) = (send F f).comap (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.comap t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).comap (A i) ≤ (x.rep i).full :=
    u.host.mono fun _ k => by rw [← k.src]; exact comap_le_full ..
  rw [image_one s h,← pull_piece,← comap_inf_tgt,F.tgt_arr,presents s ha y]
  exact F.cut_comap ..

/-! ## Assembling -/

def spec [D.Length] (hz : F.obj 0 = 0) (h : ∀ x (a : Cell x), len (F.cut a) = value a) :
    Data U C D where
  ob X := F.obj (label U X)
  arr := send F
  cut := image s
  ob_congr e := congrArg F.obj (label_congr e)
  arr_congr := send_congr F
  cut_congr := image_congr s
  ob_reflect hx hy e := by
    filter_upwards [rep_label hx,rep_label hy] with i a b
    rw [← a,← b,s.obj_bij.1 e]
  ob_lift z := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    exact ⟨_,x.fits,congrArg F.obj (label_eq (.of_forall fun _ => rfl))⟩
  cut_lift := image_ind s
  cut_len := image_len s h
  cut_bot := (image_one s (x := 0) (.of_forall fun _ => bot_le)).trans (F.cut_bot 0)
  cut_inf {A B} ha hb := by
    refine unique s (presents s hb.inf_left) (fun x => ?_)
    change _ = F.cut (piece x (A ⊓ B))
    rw [piece_inf,F.cut_inf,← presents s ha x, ← presents s hb x,
      inf_inf_inf_comm (image s _),inf_idem]
  cut_sup := image_sup s
  cut_full {X} hx := by
    rw [image_one s (x := label U X)
      ((rep_label hx).mono fun _ e => by rw [e]),
      piece_congr (label U X) ((rep_label hx).mono fun _ e => congrArg Ob.full e.symm)]
    exact F.cut_top _
  src_arr f := (send_on F f).src
  tgt_arr f := (send_on F f).tgt
  ob_zero := by rwa [label_eq (x := 0) (rep_zero_obj.mono fun _ => Eq.symm)]
  arr_id {X} hx := by
    refine (send_eq F (ident _) ?_).trans (F.arr_id (label U X))
    filter_upwards [rep_label hx, rep_ident (label U X)] with i a b
    rw [b,a]
  arr_fst {X Y} hx hy := by
    refine (send_eq F (Build.fst _ _) ?_).trans (s.arr_fst (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_fst (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_snd {X Y} hx hy := by
    refine (send_eq F (Build.snd _ _) ?_).trans (s.arr_snd (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_snd (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_comp := send_comp s
  arr_add := send_add s
  cut_map := image_map s
  cut_comap := image_comap s

theorem honest (t : F.Intersection) : D.HonestMeets where
  le_intersection z S b hb d hd h := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨a,e⟩ := s.cut_surj b.property
    rw [← e]
    let i (c : Cell x) : Set.Iic (F.obj x).full := ⟨F.cut c,F.cut_full _⟩
    refine t a (i ⁻¹' S) (fun c hc => ?_) d hd (fun c hc => h (i c) hc)
    rw [← s.cut_le,e]
    change i c ≤ b
    apply hb.2
    rintro ⟨z,hz⟩ hzS
    obtain ⟨k,rfl⟩ := s.cut_surj hz
    exact F.cut_mono (hc k hzS)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Build

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open UP.Build

public theorem upTheory : UPTheory where
  exists_model U C _ := by
    let q : (seed U C).Value := { val := value, modular := modular, nullity := nullity }
    have pb := (seed U C).weakPB_of_rank q.val value_strict q.nullity
    obtain ⟨D,F,s,hz,t⟩ := pb.exists_simulation 0 top_zero
    obtain ⟨l,r,h⟩ := s.exists_length q value_strict
    exact ⟨{ D, length := l, ranked := r, honestMeets := honest s t,
             data := spec s hz h }⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
