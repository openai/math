module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardBeta

/-!
# Betti columns on pages: sensor calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open _root_.CategoryTheory CategoryTheory SharedCat P2

namespace SharedCat.Sat

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D] [Preadditive D]
variable (X Y : T ⥤ D)

def naturalSat : (X ⟶ Y) →+ Sat X Y 0 where
  toFun := ofNat
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Preadditive.add_comp]
end SharedCat.Sat

namespace P4.Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]

section

variable (S : Sense R p I)

variable {x y z : Wrd I} {ps : List (Cut (STw p I))}

def Notates (K : WKey I → Prop) (f : S.slot x ps ⟶ S.slot y ps)
    (M : S.TestMat x y) : Prop :=
  S.Shows K (Sat.ofNat f) M

variable {S} {K : WKey I → Prop}
variable {f : S.slot x ps ⟶ S.slot y ps} {M : S.TestMat x y}

lemma Notates.comp {g N} (hf : S.Notates K f M) (hg : S.Notates (y := z) K g N) :
    S.Notates K (f ≫ g) (fun σ => N σ * M σ) := by
  rw [Notates, Sat.ofNat_comp]
  exact (Shows.comp hf hg).relax _

lemma notates_id : S.Notates K (𝟙 (S.slot x ps)) 1 := by
  rw [Notates, Sat.ofNat_id]
  exact .id

lemma Notates.zsmul (a : ℤ) (h : S.Notates K f M) : S.Notates K (a • f) (a • M) := by
  change S.Shows _ ((Sat.naturalSat _ _) _) _
  rw [map_zsmul]
  exact Shows.zsmul h _

lemma notates_sum {α : Type*} [Fintype α] {f : α → (S.slot x ps ⟶ S.slot y ps)}
    {M : α → S.TestMat x y} (h : ∀ i, S.Notates K (f i) (M i)) :
    S.Notates K (∑ i, f i) (∑ i, M i) := by
  change S.Shows _ ((Sat.naturalSat _ _) _) _
  rw [map_sum]
  exact Shows.sum _ (fun i _ => h i)

lemma Shows.notates {f : Sat (S.slot x ps) (S.slot y ps) 0}
    (h : S.Shows K f M) : S.Notates K f.nat M := by
  rw [Notates, Sat.ofNat_nat]; exact h

lemma Accurate.equal {T} (ha : S.Accurate K ps T) {g N} (hf : S.Notates K f M)
    (hg : S.Notates K g N) (h : ∀ σ, T σ → M σ = N σ) : f = g := by
  rw [← Sat.nat_ofNat f, ← Sat.nat_ofNat g, ha.eq hf hg h]

end

variable (S : Sense R p I)
variable (ps : List (Cut (STw p I))) (i : I) (c : ℝ) (V : Primary)

omit [Finite I] [LinearOrder I] in
lemma effective_single (k) : (WAtom.effective V i c k).op.Single .glob := by simp

lemma effective_admits (k) : (WAtom.effective V i c k).op.Admits S ps :=
  (effective_single i c V k).admits_glob ((WOp.effective_avail V i c k).ready S)

lemma beta_notates (r : WZone I) (k) :
    S.Notates r.Fits (S.beta ps i c V k) (fun _ => Coord.col _ k) := by
  have hm : (WAtom.effective V i c k).op.testMat p S.n = (fun _ => Coord.col _ k) := by
    funext g
    exact Coord.map_col ..
  rw [← hm]
  exact (((S.effective_admits ps i c V k).shows
    ((effective_single i c V k).fits WZone.fits_glob)).relax _).notates

lemma beta_mul_pi (k) :
    S.beta [] i c V k ≫ QSlot.π _ ps = QSlot.π _ ps ≫ S.beta ps i c V k := by
  let f := (WAtom.effective V i c k).op
  let g (qs) : Sat (S.slot 1 qs) _ 0 := (f.eval S qs).relax (by simp [f])
  have hr := S.restr_nil ps
  have hd := (S.effective_admits [] i c V k).descend hr
  have hd' : (g []).descend (hr _) (hr _) = g ps := by
    unfold g f
    rw [Sat.descend_relax, hd]
  have e := Sat.res_descend_nat (hr _) (hr _) (g [])
  rw [hd'] at e
  have E (x) : QSlot.res (S.X x) [] ps (hr x) = QSlot.π _ _ :=
    (Category.id_comp _).symm.trans (QSlot.π_res _ [] ps (hr x))
  rw [E, E] at e
  exact e.symm

end P4.Sense

namespace P4.Coord

variable {m : Type} [Fintype m] [DecidableEq m] {R : Type} [Ring R]

def line (A : Matrix m m R) (j : m) : Matrix Unit m R := .of fun _ k => A j k
def bar (B : Matrix m m R) (j : m) : Matrix m Unit R := .of fun k _ => B k j

omit [DecidableEq m] in
lemma bar_line (A B : Matrix m m R) : ∑ j, bar B j * line A j = B * A := by
  ext
  simp [bar, line, Matrix.sum_apply, Matrix.mul_apply]

lemma line_col (A : Matrix m m R) (j) (v : m → ℤ) (u : ℤ)
    (h : ∑ k, v k • A j k = (u : R)) :
    ∑ k, v k • (line A j * col R k) = u • 1 := by
  ext x y
  cases x; cases y
  simp only [Matrix.sum_apply, Matrix.smul_apply, mul_col_apply, Matrix.one_apply_eq]
  exact h.trans (zsmul_one _).symm
end P4.Coord

namespace P4

namespace Primary

variable (V : Primary)

def stamp (p : Nat.Primes) (n : ℕ) (σ : GQ) : Matrix V.obj.ι V.obj.ι (ZMod (p.val ^ n)) :=
  (V.obj.act p σ).map (PadicInt.toZModPow n)

lemma stamp_inv (p n σ) : V.stamp p n σ⁻¹ * V.stamp p n σ = 1 := by
  simp [stamp, ← Matrix.map_mul, ← map_mul]

/-- Sector coding condition at modulus p^n. -/
def Codes (p : Nat.Primes) (n : ℕ) (v : V.obj.ι → ℤ) (j : V.obj.ι)
    (φ : LocallyConstant ArchSector ℤ) : Prop :=
  ∀ δ : ArchSector, ∑ k, v k • V.stamp p n δ.gal j k = (φ δ : ZMod (p.val ^ n))
end Primary

namespace Sense

open Coord

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {S : Sense R p Unit} {ps : List (Cut (STw p Unit))}
variable {r : WZone Unit} {T : (Unit → GQ) → Prop}
variable {V : Primary} {c : ℝ}
variable (ha : S.Accurate r.Fits ps T)

abbrev mark (g : Unit → GQ) := ArchSector.ofRep (g ())

variable {j : V.obj.ι}

open Bead

include ha

lemma readCode {f : S.slot (plus V c) ps ⟶ S.slot 1 ps}
    (hf : S.Notates r.Fits f (fun g => line (V.stamp p S.n (mark g).gal) j))
    {a : S.slot 1 ps ⟶ S.slot 1 ps} {φ : LocallyConstant ArchSector ℤ}
    (hφ : S.Notates r.Fits a (fun g => φ (mark g) • 1))
    {v} (hv : V.Codes p S.n v j φ) :
    ∑ k, v k • (S.beta ps () c V k ≫ f) = a := by
  refine ha.equal (notates_sum (fun k => ((S.beta_notates ps () c V r k).comp hf).zsmul _))
    hφ (fun g _ => ?_)
  rw [Finset.sum_apply]
  exact line_col _ _ _ _ (hv _)

lemma readSplit
    {f : V.obj.ι → (S.slot (plus V c) ps ⟶ S.slot 1 ps)}
    {b : V.obj.ι → (S.slot 1 ps ⟶ S.slot (plus V c) ps)}
    (hf : ∀ j, S.Notates r.Fits (f j) (fun g => line (V.stamp p S.n (mark g).gal) j))
    (hb : ∀ j, S.Notates r.Fits (b j) (fun g => bar (V.stamp p S.n (mark g).gal⁻¹) j)) :
    ∑ j, (f j ≫ b j) = 𝟙 _ := by
  refine ha.equal (notates_sum (fun j => (hf j).comp (hb j))) notates_id (fun g _ => ?_)
  rw [Finset.sum_apply]
  exact (bar_line ..).trans (V.stamp_inv ..)

end Sense

namespace Bead.Scroll.Run

open Sense Coord

variable {C : Context} {S : Scroll C}
variable (n : S.Run)
variable (k : S.W.Probe)
variable (V : Primary) (c : ℝ)

abbrev pad (w : Wrd Unit) := k.sense.slot w [n.cut k]
abbrev palette := (n.key k.i).zone

lemma palette_accurate :
    k.sense.Accurate (n.palette k).Fits [n.cut k] (n.palette k).Labels := by
  have he : (0 : Width) infinity = 0 := rfl
  have h := (n.filed he k).eq.trans (path_cut ..)
  unfold palette
  rewrite [← n.key_canvas 0, h]
  exact k.sense.accurate_self (n.canvas_wf 0 k)

abbrev sensedRow (i : V.obj.ι) : n.pad k (plus V c) ⟶ n.pad k 1 :=
  ((n.rowHas V c i).listened k).nat

abbrev sensedHue (φ : LocallyConstant ArchSector ℤ) : n.pad k 1 ⟶ n.pad k 1 :=
  (n.listened φ k).nat

lemma rowMat (i) (g) :
    (n.rowOp V c i k.i).testMat k.p k.n g = line (V.stamp k.p k.n (mark g).gal) i := by
  ext u l
  simp only [rowOp, WOp.testMat, Matrix.map_apply, WOp.mat_prismRow]
  rfl

lemma sensedRow_notates (i) :
    k.sense.Notates (n.palette k).Fits (n.sensedRow k V c i)
      (fun g => line (V.stamp k.p k.n (mark g).gal) i) := by
  have h : (n.rowOp V c i k.i).Single (n.key k.i) := WOp.single_bettiPost _ _ _ _ _ _
  rw [← funext (n.rowMat k V c i)]
  exact ((n.rowHas ..).listenedShows k (h.fits (WZone.fits_zone _))).notates

lemma sensedHue_notates (φ) :
    k.sense.Notates (n.palette k).Fits (n.sensedHue k φ)
      (fun g => φ (mark g) • 1) := by
  have hm : (n.paintOp φ k.i).testMat k.p k.n = fun g => φ (mark g) • 1 :=
    funext (n.paintMatrix φ _ _ _)
  rw [← hm]
  exact ((n.paintHas φ).listenedShows k
    (show ∀ a ∈ (n.paintOp φ k.i).keys, (n.palette k).Fits a from by
      unfold palette
      rw [← n.key_canvas 0]
      exact n.paintKeys _ _ _)).notates

abbrev senseBeta (i : V.obj.ι) : n.pad k 1 ⟶ n.pad k (plus V c) :=
  k.sense.beta _ () c V i

lemma read_code {j v φ} (hv : V.Codes k.p k.n v j φ) :
    ∑ i, v i • (n.senseBeta k V c i ≫ n.sensedRow k V c j) =
      n.sensedHue k φ :=
  Sense.readCode (n.palette_accurate k) (n.sensedRow_notates k V c j)
    (n.sensedHue_notates k φ) hv

/-! For splitting, allow variable cutoffs. On the row side
the sensor arrow still depends only on the value at that index. -/

variable (q : S.α → ℝ)

abbrev rowTray : S.W.Tray := ⟨fun i => plus V (q i), [n.z]⟩

abbrev vrow (i : V.obj.ι) :
    (n.rowTray V q).slot ⟶ (n.paneTray 1).slot :=
  S.W.station.eval0 [n.z] (fun a => .prismRow V () (q a) (n.t.atIndex a) i)

abbrev colOp (i : V.obj.ι) (a : S.α) : WOp 1 (plus V (q a)) :=
  .prismCol V () (q a) (n.t.atIndex a) i

variable (l : Bound.Lin S.b.u q) (hc : Bound.Poly S.b.u (fun i => n.t.val i / Real.exp (q i)))

include l hc in
lemma colHas (i) : S.W.station.Has [n.z] 0 (n.colOp V q i) :=
  (S.W.works_prismCol S.light V () l n.t hc i).has

abbrev sensedCol (l : Bound.Lin S.b.u q)
    (hc : Bound.Poly S.b.u (fun i => n.t.val i / Real.exp (q i)))
    (i : V.obj.ι) : n.pad k 1 ⟶ n.pad k (plus V (q k.i)) :=
  ((n.colHas V q l hc i).listened k).nat

lemma colMat (i) (g) :
    (n.colOp V q i k.i).testMat k.p k.n g = bar (V.stamp k.p k.n (mark g).gal⁻¹) i := by
  ext l u
  simp only [colOp, WOp.testMat, Matrix.map_apply, WOp.mat_prismCol]
  rfl

lemma sensedCol_notates (i) :
    k.sense.Notates (n.palette k).Fits (n.sensedCol k V q l hc i)
      (fun g => bar (V.stamp k.p k.n (mark g).gal⁻¹) i) := by
  have h : (n.colOp V q i k.i).Single (n.key k.i) := WOp.single_bettiPre _ _ _ _ _ _
  rw [← funext (n.colMat k V q i)]
  exact ((n.colHas V q l hc i).listenedShows k (h.fits (WZone.fits_zone _))).notates

lemma sensor_split :
    ∑ i, (n.sensedRow k V (q k.i) i ≫ n.sensedCol k V q l hc i) = 𝟙 _ :=
  Sense.readSplit (n.palette_accurate k) (n.sensedRow_notates k V (q k.i))
    (n.sensedCol_notates k V q l hc)

abbrev col (i : V.obj.ι) : (n.paneTray 1).slot ⟶ (n.rowTray V q).slot :=
  S.W.station.eval0 [n.z] (n.colOp V q i)

end P4.Bead.Scroll.Run

namespace P2

variable {α : Type*}
variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : Sh I T C}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem Γmap_app_sum (s : Finset α) (f : α → (X ⟶ Y)) (d) :
    (Γmap (∑ i ∈ s, f i)).app d = ∑ i ∈ s, (Γmap (f i)).app d :=
  ((sectionsFunctor I T C) ⋙ ((evaluation T C).obj d)).map_sum f s

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem Γmap_app_zsmul (n : ℤ) (f : X ⟶ Y) (d) :
    (Γmap (n • f)).app d = n • (Γmap f).app d :=
  ((sectionsFunctor I T C) ⋙ ((evaluation T C).obj d)).map_zsmul

variable [LinearOrder I] {J : Type*} [Finite J] [LinearOrder J]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {D : Type*} [Category* D] [Abelian D]
variable {X' Y' : Sh J U D}
variable {F : C ⥤ D} {τ : TMap T U}

lemma Txn.self_natRel (S : Txn F τ X X') : S.NatRel S (𝟙 _) (𝟙 _) := by
  intro d; simp

lemma Txn.total_natRel [F.Additive] {S : Txn F τ X X'} {S' : Txn F τ Y Y'}
    [Fintype α] {f : α → (X ⟶ Y)} {g : α → (X' ⟶ Y')}
    (h : ∀ i, S.NatRel S' (f i) (g i)) :
    S.NatRel S' (∑ i, f i) (∑ i, g i) := by
  intro d
  rw [Γmap_app_sum, Γmap_app_sum, F.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun i _ => h i d)

end P2

namespace P4.Bead.Scroll.Run

variable {C : Context} {S : Scroll C}

lemma row_col (n : S.Run) (V : Primary) (q : S.α → ℝ) (l : Bound.Lin S.b.u q)
    (solid : (n.rowTray V q).Solid)
    (hc : Bound.Poly S.b.u (fun i => n.t.val i / Real.exp (q i))) :
    ∑ i, (n.vrow V q i ≫ n.col V q i) = 𝟙 _ := by
  refine solid.scan.ext_natRel solid.scan
    (fun k => 𝟙 (n.pad k (plus V (q k.i)))) (fun k => ?_) (fun _ => Txn.self_natRel _)
  rw [← sensor_split n k V q l hc]
  exact Txn.total_natRel fun i =>
    ((S.W.works_prismRow S.light V () l n.t i).has.listenedRel k).horiz
      ((n.colHas V q l hc i).listenedRel k)
end P4.Bead.Scroll.Run
end BSD

namespace BSD.P2.RepBy

open _root_.CategoryTheory CategoryTheory

universe h

variable {P : Type*} [Category.{h} P] [Preadditive P]
variable {X Y Z : Obj P} {x z : P} (r : RepBy X x) (s : RepBy Z z)

lemma split_rows {ι : Type*} [Fintype ι]
    {π : X ⟶ Y} (hπ : IsSplitMono π)
    (f : ι → (Y ⟶ Z)) (g : ι → (Z ⟶ Y))
    (h : ∑ i, (f i ≫ g i) = 𝟙 _)
    {a : ι → (x ⟶ z)} (ha : ∀ i, r.Rel s (π ≫ f i) (a i)) :
    ∃ b : ι → (z ⟶ x), ∑ i, (a i ≫ b i) = 𝟙 _ := by
  obtain ⟨⟨⟨q,hq⟩⟩⟩ := hπ
  have hp : ∑ i, ((π ≫ f i) ≫ (g i ≫ q)) = 𝟙 _ := by
    simp_rw [Category.assoc, ← Preadditive.comp_sum, ← Category.assoc (f _) _ q]
    rw [← Preadditive.sum_comp, h, Category.id_comp, hq]
  refine ⟨fun i => s.send r (g i ≫ q), ?_⟩
  have hl := congrArg (r.send r) hp
  simpa only [send_sum, send_comp r s r, (ha _).send, send_id] using hl

end BSD.P2.RepBy

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 Filter Log Scroll

variable {C : Context} {P : Width} {h : ℝ}

lemma Scroll.Run.split_expansion {S : Scroll C} (n : S.Run)
    (V : Primary) (q : S.α → ℝ) (l : Bound.Lin S.b.u q)
    (solid : (n.rowTray V q).Solid)
    (hc : Bound.Poly S.b.u (fun i => n.t.val i / Real.exp (q i)))
    (d : S.W.T)
    (detect : Mono ((Γmap (n.rowTray V q).π).app d))
    {X : S.W.vp}
    (r : RepBy ((Γ (n.rowTray V q).leaf.slot).obj d) X)
    (p : RepBy ((Γ (n.paneTray 1).slot).obj d) (n.paneVP h))
    {a : V.obj.ι → (X ⟶ n.paneVP h)}
    (ha : ∀ i, r.Rel p ((Γmap ((n.rowTray V q).π ≫ n.vrow V q i)).app d) (a i)) :
    ∃ b : V.obj.ι → (n.paneVP h ⟶ X), ∑ i, (a i ≫ b i) = 𝟙 _ := by
  have m : IsSplitMono ((Γmap (n.rowTray V q).π).app d) :=
    @IsPMat.splitMono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ solid.scan.pm
      _ _ _ r.represented ((Γmap (n.rowTray V q).π).app d) detect
  refine r.split_rows p m
    (fun i => (Γmap (n.vrow V q i)).app d) (fun i => (Γmap (n.col V q i)).app d) ?_ (fun i => ?_)
  · have e := congrArg (fun f => (Γmap f).app d) (n.row_col V q l solid hc)
    rw [Γmap_app_sum, Γmap_id] at e
    simp only [Γmap_comp, NatTrans.comp_app] at e; exact e
  · have t := ha i
    rw [Γmap_comp, NatTrans.comp_app] at t
    exact t

lemma Scroll.read_split (S : Scroll C) (hb : S.b.Bounded) (s : Spec)
    (V : Primary) (hp : eaves C s (plus V s.lo) ≤ P) (he : P infinity = h) :
    ∃ (j : ℕ)
      (b : V.obj.ι → ((S.days j).paneVP h ⟶ S.page (primaryBook C s V) P)),
      ∑ i, ((S.days j).readPrimary s V i hp he ≫ b i) = 𝟙 _ := by
  obtain ⟨j, hj⟩ := (S.days_injective hb (plus V s.lo) P).exists
  let n := S.days j
  let r := S.pageRep (primaryBook C s V) hp
  exact ⟨j, n.split_expansion V (fun _ => s.lo) (.const ..) (n.paneSolid (plus V s.lo))
    (.const _ ((j : ℝ) / Real.exp s.lo)) (S.twist P) hj r (n.paneRep he)
    (fun i => n.rel_readPrimary s V i hp he)⟩


lemma expand_split (B : Bead C) (V : Primary) (hp : B.roof V ≤ P)
    (he : P infinity = h) :
    ∃ (j : ℕ) (b : V.obj.ι → (B.paneObj h j ⟶ B.sec V P)),
      (∀ i, (b i).over (C.R.palette.live B.support)) ∧
      ∑ i, (B.expand V i P h j ≫ b i) = 𝟙 _ := by
  obtain ⟨j,b,hb⟩ := (master C).read_split (hub_bounded C) B.toSpec V hp he
  refine ⟨j, fun i => (b i).raw B.x, fun i => ?_, ?_⟩
  · exact (b i).over B.x
  have eq := congrArg ((VP.eval B.x).map) hb
  rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_id] at eq
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) eq
  rw [CategoryTheory.Functor.map_comp]
  congr 1
  exact ((master C).days j |>.readPrimary_raw B.toSpec V i hp he B.x).symm
end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
