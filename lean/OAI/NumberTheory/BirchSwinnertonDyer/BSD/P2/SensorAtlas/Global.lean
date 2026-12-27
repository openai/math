module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.FrameExt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.Order.Antisymmetrization

/-!
## Global sensor poset

This is the directed union under extension across frames. Use
antisymmetrization of the preorder of presentations (sensor within
a frame), and shrink to a small type. The map from each frame
(`put`) is defined across the local lattice by rounding up to
the nearest sensor.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.SensorAtlas
open SharedCat Colors _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Frame

variable {A : SensorAtlas} {F E K : A.Frame}

structure Pres (A : SensorAtlas) where
  frame : A.Frame
  x : frame.L
  sensor : frame.Sensor x

instance : Preorder (Pres A) where
  le s t :=
    ∃ (K : A.Frame) (p : s.frame ≤ K) (q : t.frame ≤ K), widen p s.x ≤ widen q t.x
  le_refl s := ⟨_,le_rfl,le_rfl,le_rfl⟩
  le_trans := by
    rintro s t u ⟨F,p,q,h⟩ ⟨E,p',q',h'⟩
    obtain ⟨K,a,b⟩ := exists_ge_ge F E
    refine ⟨K,p.trans a,q'.trans b,?_⟩
    rw [← widen_le_widen a,widen_trans,widen_trans] at h
    rw [← widen_le_widen b,widen_trans,widen_trans] at h'
    exact h.trans h'

abbrev Big (A : SensorAtlas) := Antisymmetrization (Pres A) (· ≤ ·)

def Pres.out (s : Pres A) : Big A := toAntisymmetrization _ s

theorem exists_out (z : Big A) : ∃ s : Pres A, s.out = z :=
  ⟨_,toAntisymmetrization_ofAntisymmetrization _ _⟩

theorem Pres.le_iff (s t : Pres A) (p : s.frame ≤ K) (q : t.frame ≤ K) :
    s.out ≤ t.out ↔ widen p s.x ≤ widen q t.x := by
  change s ≤ t ↔ _
  refine ⟨?_,fun h => ⟨K,p,q,h⟩⟩
  rintro ⟨F,_,_,h⟩
  obtain ⟨E,a,b⟩ := exists_ge_ge F K
  rw [← widen_le_widen a,widen_trans,widen_trans] at h
  rwa [← widen_le_widen b,widen_trans,widen_trans]

theorem Pres.eq_iff (s t : Pres A) (p : s.frame ≤ K) (q : t.frame ≤ K) :
    s.out = t.out ↔ widen p s.x = widen q t.x := by
  rw [le_antisymm_iff,le_antisymm_iff (a := widen _ _),le_iff s t p q,le_iff t s q p]

instance : Small.{0} (Big A) := by
  let f : ((n : ℕ) × A.Plan (Fin n) × (Σ D : Fin n → Pole, A.Eye D)) → Big A :=
    fun ⟨_,m,D,x⟩ => Pres.out ⟨m.frame D,x.val,x.sensor⟩
  refine small_of_surjective (f := f) (fun z => ?_)
  obtain ⟨t,rfl⟩ := exists_out z
  let e := Finite.equivFin t.frame.I
  let m := t.frame.plan.reindex e.symm
  let D := t.frame.pole ∘ e.symm
  have p : t.frame ≤ m.frame D :=
    Fits.le_of_same ⟨e.toEmbedding,fun i => congrArg t.frame.pos (e.symm_apply_apply i),
      fun i => (congrArg t.frame.pole (e.symm_apply_apply i)).ge⟩ rfl
  refine ⟨⟨_,m,D,_,widen_sensor p t.sensor⟩,(Pres.eq_iff _ _ le_rfl p).mpr ?_⟩
  exact widen_refl _

public def S (A : SensorAtlas) : Type := Shrink (Big A)

def shrink (A : SensorAtlas) : Big A ≃ A.S := equivShrink _

@[instance_reducible] public def partialOrder (A : SensorAtlas) : PartialOrder A.S :=
  PartialOrder.lift _ (shrink A).symm.injective

public instance : PartialOrder A.S := partialOrder A

namespace Frame

def pad (F : A.Frame) (x : F.L) : F.L :=
  ⨅ y : {y // F.Sensor y ∧ x ≤ y}, y.val

theorem pad_sensor (F : A.Frame) (x) : F.Sensor (F.pad x) :=
  IsSensor.iInf fun y => y.property.1

theorem pad_of {x} (hx : F.Sensor x) : F.pad x = x :=
  le_antisymm (iInf_le_of_le ⟨x,hx,le_rfl⟩ le_rfl) (le_iInf fun y => y.property.2)

/-- Map from a frame; fully faithful on sensors. -/
public def put (F : A.Frame) (x : F.L) : A.S :=
  shrink A (Pres.out ⟨F,F.pad x,F.pad_sensor x⟩)

theorem put_le_iff (p : F ≤ K) (q : E ≤ K) (x y) :
    F.put x ≤ E.put y ↔ widen p (F.pad x) ≤ widen q (E.pad y) := by
  change (shrink A).symm _ ≤ (shrink A).symm _ ↔ _
  rw [put,put,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact Pres.le_iff _ _ p q

theorem put_le_iff_same (F : A.Frame) (x y) : F.put x ≤ F.put y ↔ F.pad x ≤ F.pad y := by
  rw [put_le_iff le_rfl le_rfl,widen_refl,widen_refl]

public theorem put_mono (F : A.Frame) : Monotone F.put := by
  intro x y h
  rw [put_le_iff_same]
  exact le_iInf fun z =>
    iInf_le_of_le ⟨z.val,z.property.1,h.trans z.property.2⟩ le_rfl

public theorem put_le (F : A.Frame) {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    F.put x ≤ F.put y ↔ x ≤ y := by
  rw [put_le_iff_same,pad_of hx,pad_of hy]

public theorem put_widen (h : F ≤ E) {x} (hx : F.Sensor x) :
    E.put (widen h x) = F.put x := by
  rw [le_antisymm_iff,put_le_iff le_rfl h,put_le_iff h le_rfl,
    widen_refl,pad_of hx,pad_of (widen_sensor h hx)]
  exact ⟨le_rfl,le_rfl⟩

end Frame

public theorem exists_put (s : A.S) :
    ∃ (F : A.Frame) (x : F.L), F.Sensor x ∧ F.put x = s := by
  obtain ⟨z,rfl⟩ := (shrink A).surjective s
  obtain ⟨t,rfl⟩ := exists_out z
  refine ⟨t.frame,t.x,t.sensor, congrArg (shrink A)
    ((Pres.eq_iff ⟨_,_,pad_sensor t.frame t.x⟩ t le_rfl le_rfl).mpr ?_)⟩
  exact congrArg (widen le_rfl) (pad_of t.sensor)

@[expose] public section

def Frame.Has (F : A.Frame) (s : A.S) : Prop :=
  ∃ x, F.Sensor x ∧ F.put x = s

theorem Frame.Has.mono {s} (h : F.Has s) (p : F ≤ E) : E.Has s := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨_,widen_sensor p hx,put_widen p hx⟩

theorem cover (D : Set A.S) (hD : D.Finite) (F : A.Frame) :
    ∃ E ≥ F, ∀ s ∈ D, E.Has s := by
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨_,le_rfl,by simp⟩
  | @insert s D _ _ ih =>
    obtain ⟨E,p,he⟩ := ih
    obtain ⟨K,hk⟩ := exists_put s
    obtain ⟨L,q,r⟩ := exists_ge_ge E K
    exact ⟨L,p.trans q, Set.forall_mem_insert.mpr
      ⟨Frame.Has.mono hk r,fun t ht => (he t ht).mono q⟩⟩

theorem common_put (s t : A.S) :
    ∃ (F : A.Frame) (x y : F.L), F.Sensor x ∧ F.Sensor y ∧ F.put x = s ∧ F.put y = t := by
  obtain ⟨F,-,h⟩ := cover _ (Set.toFinite {s,t}) A.empty
  obtain ⟨x,hx,rfl⟩ := h s (by simp)
  obtain ⟨y,hy,rfl⟩ := h t (by simp)
  exact ⟨F,x,y,hx,hy,rfl,rfl⟩

theorem glb_put {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    IsGLB {F.put x,F.put y} (F.put (x ⊓ y)) := by
  constructor
  · exact Set.forall_mem_insert.mpr
      ⟨F.put_mono inf_le_left,by rintro _ rfl; exact F.put_mono inf_le_right⟩
  intro s h
  obtain ⟨E,p,w⟩ := cover _ (Set.finite_singleton s) F
  obtain ⟨z,hz,rfl⟩ := w s rfl
  have a : E.put z ≤ F.put x := h (by simp)
  have b : E.put z ≤ F.put y := h (by simp)
  rw [← put_widen p hx,E.put_le hz (widen_sensor p hx)] at a
  rw [← put_widen p hy,E.put_le hz (widen_sensor p hy)] at b
  rw [← put_widen p (hx.inf hy),widen_inf]
  exact E.put_mono (le_inf a b)

theorem exists_glb (s t : A.S) : ∃ u, IsGLB {s,t} u := by
  obtain ⟨F,x,y,hx,hy,rfl,rfl⟩ := common_put s t
  exact ⟨_,glb_put hx hy⟩

instance : SemilatticeInf A.S :=
  SemilatticeInf.ofIsGLB _ fun s t => (exists_glb s t).choose_spec

instance : IsDirectedOrder A.S := by
  constructor
  intro s t
  obtain ⟨F,x,y,-,-,rfl,rfl⟩ := common_put s t
  exact ⟨_,F.put_mono le_top,F.put_mono le_top⟩

theorem Frame.put_bot_le (F : A.Frame) (s) : F.put ⊥ ≤ s := by
  obtain ⟨E,p,w⟩ := cover _ (Set.finite_singleton s) F
  obtain ⟨z,-,rfl⟩ := w s rfl
  rw [← put_widen p (IsSensor.bot _),widen_bot]
  exact E.put_mono bot_le

instance : OrderBot A.S where
  bot := A.empty.put ⊥
  bot_le := A.empty.put_bot_le

@[simp] theorem Frame.put_bot (F : A.Frame) : F.put ⊥ = ⊥ :=
  le_bot_iff.mp (F.put_bot_le _)

theorem Frame.put_inf (F : A.Frame) {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    F.put (x ⊓ y) = F.put x ⊓ F.put y :=
  (glb_put hx hy).unique isGLB_pair

/-! Volume. -/

theorem Frame.put_eq (F : A.Frame) {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    F.put x = F.put y ↔ x = y := by
  simp only [le_antisymm_iff,F.put_le hx hy,F.put_le hy hx]

theorem vol_eq_of_put {x y} (hx : F.Sensor x) (hy : E.Sensor y)
    (h : F.put x = E.put y) : F.vol x = E.vol y := by
  obtain ⟨K,p,q⟩ := exists_ge_ge F E
  rw [← put_widen p hx, ← put_widen q hy,
    K.put_eq (widen_sensor p hx) (widen_sensor q hy)] at h
  rw [← vol_widen p, ← vol_widen q,h]

def v (A : SensorAtlas) (s : A.S) :=
  (exists_put s).choose.vol (exists_put s).choose_spec.choose

theorem Frame.v_put (F : A.Frame) {x} (hx : F.Sensor x) :
    A.v (F.put x) = size x / A.mass F.X :=
  vol_eq_of_put (exists_put _).choose_spec.choose_spec.1 hx
    (exists_put _).choose_spec.choose_spec.2

theorem v_bot (A : SensorAtlas) : A.v ⊥ = 0 := by
  simpa using A.empty.v_put (IsSensor.bot _)

theorem v_nn (s : A.S) : 0 ≤ A.v s := by
  obtain ⟨F,x,hx,rfl⟩ := exists_put s
  rw [F.v_put hx]
  exact div_nonneg (size_nonneg _) (A.mass_pos _).le

/-- The reference sensor. -/
def O (A : SensorAtlas) := A.empty.put ⊤

theorem v_O (A : SensorAtlas) : A.v A.O = 1 := by
  rw [O,A.empty.v_put (IsSensor.top _),empty_size,show A.empty.X = ∅ from rfl,mass_empty,div_one]

theorem Frame.put_root (p : A.empty ≤ F) : F.put (root p) = A.O :=
  put_widen p (IsSensor.top _)

theorem put_token (b : A.Block) : (A.block b).put (token b) = A.O :=
  root_block b ▸ put_root _

namespace Frame

/-- This presentation gives the reference sensor. -/
structure Rooted (F : A.Frame) (x : F.L) : Prop where
  sensor : F.Sensor x
  put : F.put x = A.O

theorem rooted_root (h : A.empty ≤ F) : F.Rooted (root h) :=
  ⟨root_sensor h, put_root h⟩

theorem Rooted.size_eq {x} (h : F.Rooted x) : size x = A.mass F.X :=
  (div_eq_one_iff_eq (A.mass_pos _).ne').mp (by rw [← F.v_put h.sensor,h.put,v_O])

open scoped Classical

/-- Pairing with a presentation of O preserves the global sensor. Proof:
widen to a frame G on E's patch where y becomes literally root,
and to a frame L combining K and G; compare sizes in L. -/
theorem put_join (p : F.Fits K) (q : E.Fits K) (extra : K.X \ F.X = E.X)
    {x y} (hx : F.Sensor x) (hy : E.Rooted y) :
    K.put (p.cyl x ⊓ q.cyl y) = F.put x := by
  obtain ⟨G,r,t,g⟩ := enlarge (Finset.Subset.refl E.X)
  obtain ⟨L,u,w,_,l⟩ := enlarge₂ (Finset.Subset.refl K.X)
    (show G.X ⊆ K.X by rw [g]; exact q.subset)
  have yroot : root t = widen r y :=
    (G.put_eq (root_sensor t) (widen_sensor r hy.sensor)).mp
      (by rw [put_root, put_widen r hy.sensor, hy.put])
  have ex : L.X \ F.X = E.X := by rw [l,extra]
  have h := fits_join (p.trans u.fits) w.fits t (ex.trans g.symm)
  rw [← put_widen u ((p.cyl_sensor hx).inf (q.cyl_sensor hy.sensor)), ← put_widen h hx]
  congr 1
  trans (p.trans u.fits).cyl x ⊓ (q.trans u.fits).cyl y
  · refine eq_of_le_of_size_eq ((widen_le ..).trans (le_inf
      (p.cyl_trans u.fits inf_le_left) (q.cyl_trans u.fits inf_le_right))) ?_
    rw [size_join _ _ ex, size_widen, size_join _ _ extra, l, Finset.sdiff_self, mass_empty, mul_one]
  · symm
    apply eq_of_le_of_size_eq
    · rw [widen_join (p.trans u.fits) w.fits t (ex.trans g.symm), yroot]
      exact inf_le_inf_left _ (r.fits.cyl_trans w.fits (widen_le ..))
    · rw [size_join _ _ ex, size_widen, ex, hy.size_eq]

variable (d : Disjoint F.X E.X)

theorem put_pair_left {x y} (hx : F.Sensor x) (hy : E.Rooted y) :
    (F.pair E d).put (A.left F.pole E.pole x ⊓ A.right F.pole E.pole y) = F.put x := by
  rw [← pair_cyl_left d, ← pair_cyl_right d]
  exact put_join _ _ (Finset.union_sdiff_cancel_left d) hx hy

theorem put_pair_right {x y} (hx : F.Rooted x) (hy : E.Sensor y) :
    (F.pair E d).put (A.left F.pole E.pole x ⊓ A.right F.pole E.pole y) = E.put y := by
  rw [inf_comm, ← pair_cyl_left d, ← pair_cyl_right d]
  exact put_join _ _ (Finset.union_sdiff_cancel_right d) hy hx

theorem put_left {x} (hx : F.Sensor x) (hy : E.Rooted ⊤) :
    (F.pair E d).put (A.left F.pole E.pole x) = F.put x := by
  have h := put_pair_left d hx hy
  rwa [A.right_top, inf_top_eq] at h

theorem put_right {y} (hx : F.Rooted ⊤) (hy : E.Sensor y) :
    (F.pair E d).put (A.right F.pole E.pole y) = E.put y := by
  have h := put_pair_right d hx hy
  rwa [A.left_top, top_inf_eq] at h

end Frame

theorem Plan.put_push {ι : Type} [Finite ι] (m : A.Plan ι)
    {D D'} (h : D ≤ D') {x} (hx : A.Sensor D x) :
    (m.frame D').put (x.push ((A.J.W.rect ι).incl h)) = (m.frame D).put x := by
  have g : m.frame D ≤ m.frame D' :=
    Fits.le_of_same ⟨.refl _,fun _ => rfl,h⟩ rfl
  have eq := put_widen g hx
  rw [widen_same g rfl,g.fits.cyl_as (.refl _) (fun _ => rfl) h,
    Wire.cyl_refl] at eq
  exact eq

theorem fresh_spec {n} (s : A.Spec n) {T : Set A.Block} (hT : Room T) :
    ∃ m : A.Plan (Fin (n+1)), Away m.X T ∧ (m.frame s.pole).Rooted s.eye.val := by
  obtain ⟨c,e⟩ := A.palette.surjective s.color
  have e' := (A.spec_color c).trans e
  have eq : (A.spec c).1 = n := congrArg Sigma.fst e'
  subst n
  obtain ⟨D,h,k,j⟩ := show (A.spec c).2.Like s from
    Quotient.exact (eq_of_heq (Sigma.mk.inj e').2)
  obtain ⟨r,hr⟩ := fresh hT c
  let b : A.Block := (c,r)
  let m := A.blockPlan b
  refine ⟨m,?_,s.eye.sensor,?_⟩
  · intro b' hb'
    have hb : b' = b := Finset.mem_singleton.mp hb'
    exact hb.symm ▸ hr
  · exact (m.put_push k s.eye.sensor).symm.trans
      ((congrArg (m.frame D).put j.symm).trans
        ((m.put_push h (sensor_token b)).trans (put_token b)))

/-- A fresh placement for a local positive sensor in which
that sensor represents O. -/
theorem fresh_plan {ι : Type} [Finite ι] (hne : Nonempty ι)
    (D : ι → Pole) {x} (hx : A.Sensor D x) (pos : 0 < size x)
    {T : Set A.Block} (hT : Room T) :
    ∃ m : A.Plan ι, Away m.X T ∧ (m.frame D).Rooted x := by
  let e := Finite.equivFinOfCardEq (Nat.sub_add_cancel (Nat.card_pos (α := ι))).symm
  let P := D ∘ e.symm
  have le : D ≤ (fun i => P (e i)) := fun i => (congrArg D (e.symm_apply_apply i)).ge
  let y := A.J.W.cyl e.toEmbedding P le x
  have hy : A.Sensor P y :=
    Wire.cyl_sensor _ _ A.J.standard.hasLengths A.J.restricts hx
  have hp : 0 < size y := by
    unfold y
    rwa [Wire.cyl_equiv,size_push_of_mono,size_push_of_mono]
  obtain ⟨m,hm,t⟩ := fresh_spec ⟨P,⟨y,hy⟩,hp⟩ hT
  refine ⟨m.reindex e,hm,hx,?_⟩
  have g : (m.reindex e).frame D ≤ m.frame P :=
    Fits.le_of_same ⟨e.toEmbedding,fun _ => rfl,le⟩ rfl
  rw [← put_widen g hx,widen_same g rfl,g.fits.cyl_as e.toEmbedding (fun _ => rfl) le]
  exact t.put

/-! Free sensors. -/

def Free (T : Set A.Block) (s : A.S) : Prop :=
  ∃ F : A.Frame, Away F.X T ∧ F.Has s

variable {T : Set A.Block} {s t : A.S}

theorem Frame.free {x} (h : Away F.X T) (hx : F.Sensor x) : Free T (F.put x) :=
  ⟨_,h,x,hx,rfl⟩

theorem free_empty (s : A.S) : Free ∅ s :=
  (exists_put s).imp fun _ h => ⟨fun _ _ => id,h⟩

theorem free_O (T : Set A.Block) : Free T A.O :=
  Frame.free (fun _ h => False.elim (Finset.notMem_empty _ h)) (IsSensor.top _)

theorem Free.common (hs : Free T s) (ht : Free T t) :
    ∃ F : A.Frame, Away F.X T ∧ F.Has s ∧ F.Has t := by
  obtain ⟨F,hF,h⟩ := hs
  obtain ⟨E,hE,h'⟩ := ht
  obtain ⟨K,p,q,e⟩ := Frame.common F E
  exact ⟨_, e.symm ▸ hF.union hE,h.mono p,h'.mono q⟩

theorem Free.inf (hs : Free T s) (ht : Free T t) : Free T (s ⊓ t) := by
  obtain ⟨F,hF,⟨x,hx,rfl⟩,y,hy,rfl⟩ := hs.common ht
  exact ⟨_,hF,_,hx.inf hy,F.put_inf hx hy⟩

theorem free_directed (T : Set A.Block) : DirectedOn (· ≤ ·) {s | Free T s} := by
  intro s hs t ht
  obtain ⟨F,hF,⟨x,-,rfl⟩,y,-,rfl⟩ := Free.common hs ht
  exact ⟨_,Frame.free hF (IsSensor.top _),F.put_mono le_top,F.put_mono le_top⟩

/-- A frame suited to the trace replication argument. -/
structure Frame.Rich (F : A.Frame) (T : Set A.Block) : Prop where
  nonempty : Nonempty F.I
  away : Away F.X T
  pos : 0 < size (⊤ : F.L)

theorem rich_common (hT : Room T) (hs : Free T s) (ht : Free T t) :
    ∃ F : A.Frame, F.Rich T ∧ F.Has s ∧ F.Has t := by
  obtain ⟨F,hF,h,h'⟩ := hs.common ht
  obtain ⟨E,p,q,a,c⟩ := F.away_nonempty hT hF
  exact ⟨E,⟨c,a,positive q⟩,h.mono p,h'.mono p⟩

end
end BSD.P2.SensorAtlas

end OAI.NumberTheory.BirchSwinnertonDyer
