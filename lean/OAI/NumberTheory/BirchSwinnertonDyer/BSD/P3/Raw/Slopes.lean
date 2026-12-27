module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Resolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect

/-!
# Shrinking and crossing

Push forward joint kernel resolutions (see P4.TreeWire), used here for a single
squeeze cube or a single guarded fork. The exact rows give acyclicity;
for Mayer–Vietoris we use a guard of zero cost at the places where the
panel is sensitive to lattice depth. The same comparison detects depth
on a burst with loss controlled by its guard.

See CrossPush for the crossing formalism.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P4 Stars SharedCat

variable {C : Context}


section
-- As in Triad.primal_absolute, but ordinary short exact.
open Triad
variable {I A : Type*} [LinearOrder I] [Category* A] [Abelian A] {J : Finset I}

lemma primal_exact (X : Triad J ⥤ A)
    (h : ∀ ⦃i a b c⦄ (l : Line i a b c),
      IsSES (X.map (homOfLE l.fst)) (X.map (homOfLE l.snd)))
    (n : ℤ) (hn : 0 < n) :
    ((cubeFr J).cochain (primal_mono.functor ⋙ X)).ExactAt n := by
  induction J using Finset.induction_on with
  | empty =>
    refine .of_isZero ?_
    rw [IsZero.iff_id_eq_zero]
    apply Cell.π_ext
    intro s e
    change (s.val.card : ℤ) = n at e
    rw [Finset.subset_empty.mp s.property, Finset.card_empty] at e
    omega
  | @insert i K hi ih =>
    let S := CubeFr.Slice.of_insert hi
    let Y := (kernel_mono hi rfl).functor ⋙ X
    have k := ih Y (fun _ _ _ _ l => h (l.ker hi rfl))
    have line (s) : Line i (Triad.kernel hi rfl (primal s))
        (primal (S.bottom s)) (primal (S.top s)) := ⟨rfl,rfl,rfl,rfl⟩
    let u : primal_mono.functor ⋙ (kernel_mono hi rfl).functor ⟶
        S.bottom.monotone.functor ⋙ primal_mono.functor :=
      { app := fun s => homOfLE (line s).fst }
    exact (S.direction.exactAt_kernel_iff (X:=primal_mono.functor ⋙ X)
      (a:=Functor.whiskerRight u X) (.of_app fun s => h (line s)) n).mp k

end


variable {B : Type*} [Category* B] [Abelian B]

/-- Star system on an exact access port. -/
public abbrev Paths.systemIn {D : Sheet C} {t p} (h : Paths D p t) (M : FAb)
    (P : Portico p (Curr C) B) : Subtype t ⥤ B where
  obj a := P.obj (D.wide a.val M)
  map {a b} f := P.map _ (h.ready a.property b.property (leOfHom f) M)
  map_id a := by
    rw [P.congr_map (D.shift_refl (h.valid _ a.property) M), P.map_id]
  map_comp f g := by
    rw [P.map_map,P.congr_map ((h.pass (leOfHom f)).shift_shift (h.pass (leOfHom g)) M)]

section
/-! Resolution at a coefficient and a panel. -/

open Ribbon Wide

variable {I : Type} {s : I → Set ℝ} {u : I → ℝ} {J : Finset ℝ}
variable {X : I → Corners J → Ribbon} {f : I → ℝ → ℝ}
variable (r : Resolution C u s X f) (i : I) (M : FAb)

private lemma can (a) : (r.wide a i).CanPush (C.R.eval.obj M.obj) :=
  (r.frame a i).canPush _

private lemma strict {a b} (h : a ≤ b) :
    ((r.map h i).push _ (can r i M a) (can r i M b)).Fits 1 :=
  ((r.travels h).fits i).push _ _ _

variable {p : Panel} (P : Portico p (Curr C) B)

@[instance_reducible]
def grid : Triad J ⥤ B where
  obj a := P.obj ((r.wide a i).push _ (can r i M a))
  map h := P.map _ (p.ready (strict r i M (leOfHom h)))
  map_id a := by
    refine Eq.trans (P.congr_map ?_ _) (P.map_id _)
    rw [r.id a i, Hom.push_id]
  map_comp g h := by
    rw [P.map_map]
    refine P.congr_map ?_ _
    rw [← Hom.push_comp, r.comp]

def floorCube := Triad.primal_mono.functor ⋙ grid r i M P

lemma floor_exact (n : ℤ) (hn : 0 < n) :
    ((cubeFr J).cochain (floorCube r i M P)).ExactAt n :=
  primal_exact _ (fun _ _ _ _ l =>
    P.isSES (((r.bond l).ses i).push_wses _ (r.frame _ _) (r.frame _ _) (r.frame _ _))) n hn

end

namespace Sheet
variable (D : Sheet C)

/-! Singleton camps and trimming. -/

def fieldSet (a : Spokes) (_ : Unit) : Set ℝ := (D.ribbon a).axes C

lemma bounded {a} (ha : Valid C a) : Ribbon.Basecamp (D.fieldSet a) :=
  ⟨_,fun _ => ((D.valid ha).finite.cast_ncard_eq).ge⟩

lemma camp {a b} (ha : Valid C a) (h : a.face ⊆ b.face) :
    Ribbon.Camp C 0 (D.fieldSet b) (fun _ => D.ribbon a) :=
  ⟨.const _ (D.valid ha),fun _ => Set.union_subset_union h (Set.Subset.refl _)⟩

-- as plain_trim
lemma trim {a b : Spokes} {s : Set ℝ}
    (hf : a.face = b.face) (hr : a.root = b.root)
    (hs : ∀ i ∈ s, a.Leaf i)
    (hl : ∀ i, a.Leaf i → b.wind i ≤ a.wind i)
    (he : ∀ i, a.Leaf i → i ∉ s → b.wind i = a.wind i) :
    (D.ribbon a).Trim (D.ribbon b) s where
  root := hr
  coeff := rfl
  base := rfl
  scale := rfl
  mem i := by
    rw [Ribbon.mem_leaves,Ribbon.mem_leaves]
    change b.Leaf i ↔ a.Leaf i ∨ _
    rw [Aster.Leaf, ← hf, ← hr]
    exact ⟨Or.inl,fun h => h.elim id (hs i)⟩
  spoke_le i hi := hl i ((Ribbon.mem_leaves _).mp hi)
  spoke i hi := he i ((Ribbon.mem_leaves _).mp hi)

variable {t : Spokes → Prop} {p : Panel} {J : Finset ℝ}
variable (e : Shrinking t J)

@[instance_reducible]
def ridges (s : Subsets J) := D.ribbon (e.stars.obj s).val

-- as plain_shrink
lemma squeeze : Ribbon.Squeeze (D.ridges e) id where
  inj := Set.injOn_id _
  active i hi := (Ribbon.mem_leaves _).mpr (e.leaf i hi)
  trim r s h := by
    rw [Set.image_id]
    change (D.ribbon (e.base.shrink _ _)).Trim (D.ribbon (e.base.shrink _ _)) _
    refine D.trim rfl rfl (fun i hi => e.leaf i (s.property hi.1)) ?_ ?_
    · intro i _
      rw [Aster.shrink_wind,Aster.shrink_wind]
      by_cases m : i ∈ r.val
      · rw [ite_eq_left m, ite_eq_left (h m)]
      · rw [ite_eq_right m]; split
        · exact e.le i
        · exact le_rfl
    · intro i _ m
      have v : i ∈ s.val ↔ i ∈ r.val :=
        ⟨fun a => by_contra fun b => m ⟨a,b⟩, fun a => h a⟩
      simp only [Aster.shrink_wind,v]

lemma summit (h : t ≤ Valid C) :
    Ribbon.Summit C 0 (D.fieldSet e.base) (fun _ => D.ridges e) (fun _ => id) :=
  .of_squeeze (D.bounded (h _ e.good_base))
    (fun s => D.camp (h _ (e.stars.obj s).property) (Finset.Subset.refl _))
    (fun _ => D.squeeze e)

lemma panel_square (P : Portico p (Curr C) B) {X Y T Z : Wide (Place ℚ) (Curr C)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ T} {v : T ⟶ Z}
    {hf : p.Ready f} {hg : p.Ready g} {hu : p.Ready u} {hv : p.Ready v}
    (w : f ≫ g = u ≫ v) :
    P.map _ hf ≫ P.map _ hg = P.map _ hu ≫ P.map _ hv := by
  rw [P.map_map,P.map_map,P.congr_map w]

def ridgeIso (r : Ribbon.Resolution C 0 (D.fieldSet e.base)
    (fun _ => D.ridges e) (fun _ => id)) (h : Paths D p t) (M)
    (P : Portico p (Curr C) B) :
    e.diagram (h.systemIn M P) ≅ floorCube r () M P :=
  NatIso.ofComponents
    (fun s => P.iso (D.connect (e.stars.obj s).val M)
      (p.ready (D.fits_connect_hom _ _)) (p.ready (D.fits_connect_inv _ _)))
    (fun {s t} f => by
      apply panel_square
      erw [r.primal (leOfHom f)]
      exact D.shift_connect ..)

end Sheet

public lemma Paths.shrinkIn {D : Sheet C} {t p} (h : Paths D p t) (M)
    (P : Portico p (Curr C) B) :
    AcyclicShrink (h.systemIn M P) := by
  intro J e n hn
  obtain ⟨r⟩ := (D.summit e h.valid).resolve
  exact (exactAt_iff_of_quasiIsoAt
    ((cubeFr J).cochainFunctor.mapIso (D.ridgeIso e r h M P)).hom _).mpr
      (floor_exact r () M P n hn)

variable {a b c d : Spokes} {i : ℝ} {g : Place ℚ →₀ ℝ}

namespace Sheet
variable (D : Sheet C)

/-- Push the fork across. The Mayer–Vietoris and depth
results follow formally from this. -/
public lemma crossing (h : Ribbon.Fenced (D.ribbon a) (D.ribbon b) (D.ribbon c) (D.ribbon d) i g)
    (ha : Valid C a) (hb : Valid C b) (hc : Valid C c) (hd : Valid C d)
    (M : FAb) :
    Nonempty (Crossing (D.shift D a b M) (D.shift D a c M) (D.shift D b d M) (.shift g)) := by
  have val : Ribbon.Valley C 0 (D.fieldSet d)
      (fun _ => D.ribbon a) (fun _ => D.ribbon b)
      (fun _ => D.ribbon c) (fun _ => D.ribbon d)
      (fun _ => i) (fun _ => g) :=
    ⟨D.bounded hd, D.camp ha ((h.xl.le.trans h.lm.le).1),
      D.camp hb h.lm.le.1, D.camp hc h.rm.le.1, D.camp hd (Finset.Subset.refl _),
      fun _ => h,.const ..⟩
  obtain ⟨r⟩ := val.bridge
  unfold shift wide
  rw [motor_eq C]
  exact Crossing.of_push (C.R.eval.obj M.obj)
    ((D.ribbon _).frame _) ((D.ribbon _).frame _)
    ((D.ribbon _).frame _) ((D.ribbon _).frame _)
    (r.src.K.frame ()) (r.tgt.K.frame ())
    (r.iso ()) (r.src.bond.ses ()) (r.tgt.bond.ses ()) (r.square ())
    (Ribbon.Restrict.fits ⟨h.xl.le,h.xl.root,rfl,le_rfl⟩ (D.valid ha) (D.valid hb))
    (r.travels.fits ()) (r.inverse.fits ())

end Sheet

/-! Bursts -/

variable (D : Sheet C)

namespace Refill

lemma leaf_iff (h : Refill i a b) (j) : a.Leaf j ↔ b.Leaf j := by
  rw [Aster.Leaf,Aster.Leaf,h.face,h.root]

lemma symm (h : Refill i a b) : Refill i b a :=
  ⟨(h.leaf_iff _).mp h.leaf,h.root.symm,h.face.symm,
    fun j hj n => (h.other j ((h.leaf_iff _).mpr hj) n).symm⟩

lemma trans (h : Refill i a b) (k : Refill i b c) : Refill i a c :=
  ⟨h.leaf,h.root.trans k.root,h.face.trans k.face,
    fun j hj n => (h.other j hj n).trans (k.other j ((h.leaf_iff _).mp hj) n)⟩

lemma trim (h : Refill i a b) (hl : b.wind i ≤ a.wind i) :
    (D.ribbon a).Trim (D.ribbon b) {i} :=
  D.trim h.face h.root (by simpa using h.leaf)
    (fun j hj => if e : j = i then e ▸ hl else (h.other _ hj e).ge) (fun j hj n => (h.other j hj n).symm)

lemma setWind (hi : a.Leaf i) (w) : Refill i a (a.setWind i w) :=
  ⟨hi,rfl,rfl,fun _ _ n => (Aster.setWind_wind_of_ne _ n _).symm⟩

end Refill

namespace Sheet
open P2 Rx

public lemma forking (l : Refill i a b) (r : Refill i a c) (m : Refill i a d)
    (hl : b.wind i ≤ a.wind i) (hr : c.wind i ≤ a.wind i)
    (hml : d.wind i ≤ b.wind i) (hmr : d.wind i ≤ c.wind i)
    (balance : (a.spoke i).profile + (d.spoke i).profile =
      (b.spoke i).profile + (c.spoke i).profile) :
    Ribbon.Forking (D.ribbon a) (D.ribbon b) (D.ribbon c) (D.ribbon d) i where
  leaf := (Ribbon.mem_leaves _).mpr l.leaf
  xl := l.trim D hl
  xr := r.trim D hr
  lm := (l.symm.trans m).trim D hml
  rm := (r.symm.trans m).trim D hmr
  balance := Seam.toProfile_injective balance

public lemma detect (fk : Ribbon.Forking (D.ribbon a) (D.ribbon b) (D.ribbon c) (D.ribbon d) i)
    (ha : Valid C a) (hb : Valid C b) (hc : Valid C c) (hd : Valid C d)
    (hg : Guards
      (ofSeam ((a.spoke i).profile - (c.spoke i).profile))
      (ofSeam ((a.spoke i).profile - (b.spoke i).profile))
      (Pole.uniform g))
    (M : FAb) (v : Place ℚ) (t : ℝ) :
    (((D.wide b M).band v).depth t).pull ((D.shift D a b M).localMap v).mapL ⊓
    (((D.wide c M).band v).depth t).pull ((D.shift D a c M).localMap v).mapL ≤
    ((D.wide a M).band v).depth (t - g v) := by
  have fence : Ribbon.Fenced (D.ribbon a) (D.ribbon b) (D.ribbon c) (D.ribbon d) i g :=
    ⟨fk,hg.symm⟩
  obtain ⟨r⟩ := D.crossing fence ha hb hc hd M
  exact r.detect v (sub_le_self _ (fence.nonneg v)) (by simp [Wide.Toll.edge, sub_eq_add_neg,add_comm])

end Sheet

namespace Burst
open P2 Rx

lemma left_le (h : Burst i a b c) : b.wind i ≤ a.wind i :=
  fun r t => (h.wind r t).symm ▸ le_add_of_nonneg_right ((c.wind i r).nonneg t)

/-- Detection on the two subwindows, with depth loss given by the guard. -/
public lemma detect (h : Burst i a b c)
    (ha : Valid C a) (hb : Valid C b) (hc : Valid C c)
    (M : FAb)
    (hg : Guards (ofSeam (b.spoke i).profile) (ofSeam (c.spoke i).profile)
      (Pole.uniform g))
    (v : Place ℚ) (t : ℝ) :
    (((D.wide b M).band v).depth t).pull ((D.shift D a b M).localMap v).mapL ⊓
    (((D.wide c M).band v).depth t).pull ((D.shift D a c M).localMap v).mapL ≤
    ((D.wide a M).band v).depth (t - g v) := by
  let d := a.setWind i 0
  have ref : Refill i a d := .setWind h.left.leaf _
  have hd : Valid C d := by
    refine ⟨ha.live,fun j => ?_⟩
    unfold d
    obtain rfl|n := eq_or_ne j i
    · rw [Aster.setWind_wind_self]; exact .const _
    rw [Aster.setWind_wind_of_ne _ n]; exact ha.lc _
  have le (w : Spoke) : d.wind i ≤ w := by
    rw [show d.wind i = 0 from Aster.setWind_wind_self ..]
    exact fun _ => Window.zero_le _
  have m : (d.spoke i).profile = 0 := by
    ext z
    rw [(hd.spoke _).apply]
    simp [Aster.spoke,d]
  have x : (a.spoke i).profile = (b.spoke i).profile + (c.spoke i).profile := by
    ext z
    rw [Profile.add_apply,(ha.spoke _).apply,(hb.spoke _).apply,(hc.spoke _).apply]
    exact h.wind _ _
  have fk := D.forking h.left h.right ref h.left_le h.symm.left_le (le _) (le _)
    (by rw [x,m,add_zero])
  exact D.detect fk ha hb hc hd (by rwa [x,add_sub_cancel_left,add_sub_cancel_right]) M v t

end Burst

/-! Guard for binary cuts. -/

open Common P2
namespace Waiver
variable {F : Level} {n : Node}

@[expose] public def Free (n : Node) (p : Nat.Primes) :=
  match n with
  | .glob S => p ∉ S
  | .laur _ => False
  | .disc q => p = q

lemma short (w : FPlace F) (h : Free n w.p)
    (ha : n.Ok C.model.axes a) (hi : a.Leaf i) :
    ShortWind (Guard.period w) (a.wind i) := by
  cases n with
  | glob => exact (ha.2 i hi).mono (Node.reach_le h)
  | laur => contradiction
  | disc q =>
    rw [← (h : w.p = q)] at ha
    exact ha.2 i hi

lemma inertia {p} (h : Free n p) : (ratPlace p).inertia ≤ n.ker := by
  cases n with
  | glob => exact GalRam.inertia_le_subgroup _ (by simpa)
  | laur => contradiction
  | disc q => exact GalRam.inertia_le_subgroup _ (by simpa)

lemma relative (w : FPlace F) (h : Free n w.p) :
    w.inertiaOver ℚ ≤ n.ker.map F.res := by
  let i := F.toIntermediateField.val
  let v := ratPlace w.p
  have e : (GalAbs.quotient i).toMonoidHom = F.res := by
    ext g x
    exact (GalAbs.quotient_apply i g x).trans (Level.coe_res g x).symm
  have b : (v.over i).below ℚ = w.below ℚ :=
    (v.below_over _).trans w.below_rat.symm
  obtain ⟨σ,k⟩ := FPlace.exists_smul_eq b
  erw [← k, FPlace.inertiaOver_smul, ← v.map_inertia i, e]
  have nor := Subgroup.Normal.map (inferInstance : n.ker.Normal) F.res F.surjective_res
  rintro _ ⟨x,hx,rfl⟩
  exact nor.conj_mem x (Subgroup.map_mono (inertia h) hx) σ

/-- One profile at level F. Opposite interactions on the short strip
cannot occur over a free prime if positive loci never meet at the same
time within an unramified colour. -/
public lemma waiver {w : FPlace F} (h : Free n w.p) {p q : Profile} (l : q.AtLevel F)
    (narrow : ∀ x y, 0 < p x → 0 < q y → |y.t - x.t| < Guard.period w)
    (apart : ∀ x y, 0 < p x → 0 < q y → x.t = y.t → ¬ n.Agree x.g y.g) :
    cost F (.finite w) (.ofSeam p) (.ofSeam q) = 0 := by
  apply cost_fin_zero
  intro x y px qy same
  let z := F.liftTime x
  have time := same.t_eq (narrow z (F.liftTime y) px qy)
  obtain ⟨u,hu,e⟩ := relative w h ((Guard.sameOrbit_iff_of_eq time).mp same)
  let y' : TimeAxis := ⟨y.t,z.g * u⟩
  have eq : F.resTime y' = y := by
    have rz : F.res z.g = x.g := congrArg (fun z : F.Time => z.g) (F.resTime_liftTime x)
    ext : 1
    · rfl
    · change F.res (z.g * u) = _
      rw [map_mul,rz,e,mul_inv_cancel_left]
  have q' : 0 < q y' := by rw [l (eq.trans (F.resTime_liftTime y).symm)]; exact qy
  exact apart z y' px q' time (by simpa [Node.Agree,y'])

@[expose] public def Thin (n : Node) (g : Place ℚ →₀ ℝ) : Prop :=
  ∀ p, Free n p → g (.finite (ratPlace p)) = 0

lemma guards {p q : Profile} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (kp : p.Compact) (kq : q.Compact) {δ : ℝ} (d : 0 < δ)
    (gap : ∀ x y, 0 < p x → 0 < q y → n.Agree x.g y.g → δ ≤ |x.t - y.t|)
    (small : ∀ {F : Level} (w : FPlace F), Free n w.p →
      ∀ x y, 0 < p x → 0 < q y → |y.t - x.t| < Guard.period w) :
    ∃ g, Guards (.ofSeam p) (.ofSeam q) (Pole.uniform g) ∧ Thin n g := by
  obtain ⟨K,hK⟩ := p.level
  obtain ⟨L,hL⟩ := q.level
  let E := K ⊔ L
  have qe : q.AtLevel E := hL.mono le_sup_right
  have c : FiniteCosts E (.ofSeam p) (.ofSeam q) :=
    finiteCosts_gap d p0 q0 kp kq fun x y u v e => gap x y u v (.of_eq e)
  refine ⟨_, c.guards_uniform ⟨hK.mono le_sup_left,.zero _,.zero _⟩
    ⟨qe,.zero _,.zero _⟩,fun r hr => leastUniformGuard_zero ?_⟩
  rintro (w|w) e
  · rw [Place.below,w.below_rat] at e
    have h : Free n w.p := (show w.p = r from Place.finite.inj e).symm ▸ hr
    refine waiver h qe (small w h) ?_
    intro x y u v a b; simpa [a] using d.trans_le (gap x y u v b)
  · contradiction

lemma compact {p q : Profile} (hp : p.Compact) (hq : q.Compact) : (p-q).Compact := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  refine ⟨max s t,fun z h => ?_⟩
  by_cases e : p z = 0
  · exact le_max_of_le_right (ht z (by simpa [e] using h))
  exact le_max_of_le_left (hs z e)

variable (x : BinaryCut ℝ G) (h : x.Within (n.Ok C.model.axes))

open BinaryCut

include h in
public lemma forking : Ribbon.Forking (D.ribbon x.parent) (D.ribbon x.left)
    (D.ribbon x.right) (D.ribbon x.meet) x.i := by
  have l : Refill x.i x.parent x.left := .setWind x.leaf _
  have r : Refill x.i x.parent x.right := .setWind x.leaf _
  have m : Refill x.i x.parent x.meet := .setWind x.leaf _
  refine D.forking l r m (by simpa [left] using x.u_le) (by simpa [right] using x.v_le)
    (by simpa [left,meet] using x.both_u) (by simpa [right,meet] using x.both_v) ?_
  ext z
  rw [Profile.add_apply,Profile.add_apply,
    (h.parent.sound.spoke _).apply,(h.meet.sound.spoke _).apply,
    (h.left.sound.spoke _).apply,(h.right.sound.spoke _).apply]
  simp [Aster.spoke,left,right,meet,x.hi,x.lo]

include h in
public lemma fenced : ∃ g, Ribbon.Fenced (D.ribbon x.parent) (D.ribbon x.left)
    (D.ribbon x.right) (D.ribbon x.meet) x.i g ∧ Thin n g := by
  have fk := forking D x h
  have b : Spoke.Bisect (x.parent.spoke x.i) (x.left.spoke x.i)
      (x.right.spoke x.i) (x.meet.spoke x.i) :=
    fk.bisect h.parent.sound.arithmetic h.left.sound.arithmetic
      h.right.sound.arithmetic h.meet.sound.arithmetic
  obtain ⟨δ,hδ,sep⟩ := x.sep
  refine Exists.imp (fun _ e => ⟨⟨fk,e.1⟩,e.2⟩) (guards (n := n) b.nonneg_left b.flip.nonneg_left
    (compact b.valid.compact b.l_valid.compact)
    (compact b.valid.compact b.r_valid.compact) hδ ?_ ?_)
  · intro z y p q e
    rw [Profile.sub_apply,b.valid.apply,b.l_valid.apply,sub_pos] at p
    rw [Profile.sub_apply,b.valid.apply,b.r_valid.apply,sub_pos] at q
    unfold Aster.spoke at p q
    rw [(h.parent.hue _).eq_of e,(h.left.hue _).eq_of e] at p
    exact sep y.g _ _ (by simpa [left,x.hi] using p) (by simpa [right,x.hi] using q)
  · intro F w hw z y p q
    obtain ⟨s,t,l,k⟩ := short w hw h.parent x.leaf
    rw [Profile.sub_apply,b.valid.apply,b.l_valid.apply,sub_pos] at p
    rw [Profile.sub_apply,b.valid.apply,b.r_valid.apply,sub_pos] at q
    obtain ⟨k₁,k₂⟩ := k z.g z.t ((Window.nonneg ..).trans_lt p)
    obtain ⟨k₃,k₄⟩ := k y.g y.t ((Window.nonneg ..).trans_lt q)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma Thin.prin {S} (h : Thin (.glob S) g) : (Panel.prin S).Affords (.shift g) := by
  rintro (w|w) d ⟨e,_⟩
  · have z := h w.p (by simpa [Free] using e)
    rw [← w.below_rat] at z
    simp at z
    simp [Wide.Toll.edge,z]
  · simp at e

lemma Thin.node (h : Thin n g) : n.panel.Affords (.shift g) := by
  cases n with
  | glob => exact h.prin
  | laur => exact fun _ _ e => e.elim
  | disc q =>
    rintro _ d ⟨rfl,_⟩
    simp [Wide.Toll.edge,h q rfl]

end Waiver

lemma Sheet.dead (ha : Valid C a) (m : a.mask = ∅) (M : FAb) :
    IsZero (D.wide a M) := by
  rw [D.wide_eq]
  have z : IsZero (D.source a) :=
    Ribbon.isZero_of_dead (D.valid ha) (Set.not_nonempty_iff_eq_empty.mpr m)
  rw [IsZero.iff_id_eq_zero]
  unfold Sheet.pushed
  rw [← Wide.Hom.push_id, z.eq_of_src (𝟙 _) 0, Wide.Hom.push_zero]

lemma subdivision {n : Node} {p : Panel}
    (k : Paths D p (n.Ok C.model.axes)) (M)
    (P : Portico p (Curr C) B)
    (pay : ∀ g, Waiver.Thin n g → p.Affords (.shift g)) :
    Subdivision (k.systemIn M P) where
  empty x m := P.isZero (D.dead (k.valid _ x.property) m M)
  pullback x h := by
    obtain ⟨g,fence,thin⟩ := Waiver.fenced D x h
    obtain ⟨r⟩ := D.crossing fence h.parent.sound h.left.sound h.right.sound h.meet.sound M
    refine r.pullback P (pay g thin) (k.ready h.right h.meet x.rightMeet M) ?_
    have pass {a b} (ha : n.Ok C.model.axes a) (hb : n.Ok C.model.axes b) (h : a ≤ b) :
        Pass D D a b := ⟨le_rfl,h,ha.sound,hb.sound⟩
    rw [(pass h.parent h.left x.toLeft).shift_shift (pass h.left h.meet x.leftMeet),
      (pass h.parent h.right x.toRight).shift_shift (pass h.right h.meet x.rightMeet)]

public lemma Sheet.subVIn (n : Node) (M) (P : Portico n.panel (Curr C) B) :
    Subdivision ((Paths.node D n).systemIn M P) :=
  subdivision D (.node D n) M P (fun _ h => h.node)

public lemma Sheet.subYIn (S M) (P : Portico (.prin S) (Curr C) B) :
    Subdivision ((Paths.principal D S).systemIn M P) :=
  subdivision D (.principal D S) M P (fun _ h => h.prin)

public lemma Paths.shrinking {D : Sheet C} {t p} (h : Paths D p t) (M) :
    AcyclicShrink (h.system M) :=
  h.shrinkIn M p.portico

public lemma Sheet.subV (n M) : Subdivision (D.systemV n M) :=
  D.subVIn n M n.panel.portico

public lemma Sheet.subY (S M) : Subdivision (D.systemY S M) :=
  D.subYIn S M (Panel.prin S).portico

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
