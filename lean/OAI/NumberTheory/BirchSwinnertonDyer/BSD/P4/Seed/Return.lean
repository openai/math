module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Strips
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Retract

/-!
# Return from spectator

The second window, of reference duration, is unit-shaped. Thus an
endomorphism of the pair can be read simply as one on the first window.
This reading commutes with tensoring a test endomorphism with the
identity on the spectator, even after base change.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category SharedCat Log P2 P3

namespace Spectator

open Proj RawOver
variable {A A' : Type*} [Ring A] [Ring A']
    {S T U : Subring A} {S' T' U' : Subring A'}
    (K : Kronecker (ctrl S) (ctrl T) (ctrl U)) (h : S ≤ U)
    (L : Kronecker (ctrl S') (ctrl T') (ctrl U'))
    (f : A →+* A')
    (s : ∀ x ∈ S, f x ∈ S') (t : ∀ x ∈ T, f x ∈ T') (u : ∀ x ∈ U, f x ∈ U')
    (X : RawOver S) {Y : RawOver T}
    (m : Relabel (one (ctrl T)) Y)

def code : Relabel ((enlarge h).obj X) (K.obj X Y) :=
  (K.runit (enlargeReindex h) X).symm.trans ((Relabel.refl X).kron K m)


def playback (a : K.obj X Y ⟶ K.obj X Y) :=
  (code K h X m).iso.hom ≫ a ≫ (code K h X m).iso.inv

lemma compare_inv :
    ((compareKron f K L s t u).app X Y).inv = (baseChangeKron K L f s t u X Y).hom := by
  have e : ((compareKron f K L s t u).app X Y) =
      (baseChangeKron K L f s t u X Y).iso.symm := by
    apply Iso.ext
    rfl
  exact congrArg Iso.inv e

variable (z : End ((baseChange f s).obj X))

private lemma chain {B : Type*} [Ring B] {X Y Z : Raw B} (v : Relabel X Y) (w : Relabel Y Z)
    (g : X ⟶ X) (p : Z ⟶ Z)
    (h : ∀ i x y, p.mat i ((v.trans w).e i x) ((v.trans w).e i y) = g.mat i x y) :
    g ≫ v.hom ≫ w.hom = v.hom ≫ w.hom ≫ p := by
  rw [← assoc v.hom,Relabel.hom_comp]
  exact Relabel.square_hom _ _ _ _ h

private lemma natural :
    let g := ((baseChange f u).map (code K h X m).iso.hom).raw
    let b := ((compareKron f K L s t u).app X Y).inv.raw
    let p := (L.map z (𝟙 ((baseChange f t).obj Y))).raw
    z.raw ≫ g ≫ b = g ≫ b ≫ p := by
  rw [compare_inv]
  let v := ((code K h X m).baseChangeOver f u).raw
  let w := (baseChangeKron K L f s t u X Y).raw
  dsimp only
  change z.raw ≫ v.hom ≫ w.hom = v.hom ≫ w.hom ≫ _
  refine chain v w z.raw _ ?_
  rintro _ i j
  change z.mat () i j * f (Y.e () (m.e () ()) (m.e () ())) = z.mat () i j
  have : Y.e () (m.e () ()) (m.e () ()) = 1 := (m.natural ..).trans (Matrix.one_apply_eq ..)
  rw [this,map_one,mul_one]

private lemma diagram {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) {X Y : C} {T : D}
    (i : X ≅ Y) (b : T ≅ F.obj Y) (p : T ⟶ T) (a : Y ⟶ Y)
    (z : End (G.obj (F.obj X)))
    (fix : F.map a ≫ b.inv ≫ p = b.inv ≫ p)
    (natur : z ≫ G.map (F.map i.hom) ≫ G.map b.inv =
      G.map (F.map i.hom) ≫ G.map b.inv ≫ G.map p) :
    G.map (F.map (i.hom ≫ a ≫ i.inv)) ≫ z = z := by
  rw [← cancel_mono (G.map (F.map i.hom) ≫ G.map b.inv),assoc,natur]
  simp only [← Functor.map_comp]
  rw [← assoc, ← Functor.map_comp,assoc,assoc,Iso.inv_hom_id,comp_id,
    F.map_comp,assoc,fix]


lemma fixes (a : K.obj X Y ⟶ K.obj X Y)
    (fix : let r := ((compareKron f K L s t u).app X Y).inv ≫ L.map z (𝟙 _)
      (baseChange f u).map a ≫ r = r) :
    (Raw.baseChange f).map (playback K h X m a).raw ≫ z.raw = z.raw :=
  diagram (baseChange f u) (forget U') (code K h X m).iso
    ((compareKron f K L s t u).app X Y) _ a z.raw fix
    (natural K h L f s t u X m z)

end Spectator

open Odd.Trip.Couple Fence
variable {R : Realization} [R.World] {p : Nat.Primes}

omit [R.World] in
lemma Loom.track_eq (w : Loom R p) (s : ℝ) :
    track p s w.d = (w.pane s).τ := by
  rw [pane,Pane.band_τ,max_eq_right (w.end_ge s)]
  rfl


namespace Gate
variable (a : Gate R p)

abbrev desk (h : ℝ) :=
  (a.q.K R).obj ((a.q.wx R).obj (track p a.s h)) a.Y

abbrev leave (h : ℝ) : a.desk h ⟶ a.pair :=
  (a.q.K R).map (a.rx h) (𝟙 _)

abbrev xf : a.t.test.obj a.pair ⟶ a.square :=
  a.window.hom ≫ a.t.tensor.map a.α (𝟙 _)

def Wins (f : a.pair ⟶ a.pair) : Prop :=
  a.t.test.map f ≫ a.xf = a.xf


variable (e : (a.b:ℝ) = R.b)

include e in
lemma label_exists : Nonempty (Proj.Relabel (a.q.R₁ R) a.Y) := by
  have h : (a.y.pane 0).τ = R.ref := by
    rw [← Loom.track_eq]
    change track p 0 a.b = _
    simp [e,track]
    rfl
  suffices Nonempty (Proj.Relabel (Raw.unit R.A) a.Y.raw) by
    obtain ⟨l⟩ := this
    exact ⟨⟨l.e,l.natural⟩⟩
  change Nonempty (Proj.Relabel _ (R.rectW.obj (Box.single a.y.dir (a.y.pane 0).τ)))
  rw [h,Box.single_ref]
  exact ⟨R.rep.unitLabel⟩

def label := (a.label_exists e).some

abbrev tag (X) := Spectator.code (a.q.K R) (a.q.cross R).left X (a.label e)

variable (f : a.pair ⟶ a.pair)

abbrev single :=
  Spectator.playback (a.q.K R) (a.q.cross R).left a.X (a.label e) f

abbrev solitary : a.x.win a.s ⟶ a.x.win a.s := (a.single e f).raw

lemma solitary_fixes (hw : a.Wins f) :
    (R.eye p a.n).map (a.solitary e f) ≫ a.x.ticket a.n a.s a.J =
      a.x.ticket a.n a.s a.J := by
  rw [← Loom.read_tap]
  change (R.evalMod _).map ((Raw.baseChange (R.reduce (p.val ^ a.n))).map (a.solitary e f)) ≫
    (R.evalMod _).map a.α.raw = (R.evalMod _).map a.α.raw
  rw [← Functor.map_comp]
  exact congrArg _ (Spectator.fixes _ _ _ _ _ _ _ a.X (a.label e) a.α f hw)

private lemma low {A : Type*} [Ring A] (r : Rank A)
    {X P D H : Raw A} (i : X ≅ P) (k : H ≅ D) (p : P ⟶ D) (q : D ⟶ P) :
    r.raw (i.hom ≫ (p ≫ q) ≫ i.inv) ≤ r.raw (𝟙 H) := by
  calc
    _ ≤ r.raw ((p ≫ q) ≫ i.inv) := r.raw_comp_le_right ..
    _ ≤ r.raw (p ≫ q) := r.raw_comp_le_left ..
    _ ≤ r.raw q := r.raw_comp_le_right ..
    _ = r.raw (k.inv ≫ 𝟙 H ≫ k.hom ≫ q) := by rw [id_comp,Iso.inv_hom_id_assoc]
    _ ≤ _ := (r.raw_comp_le_right ..).trans (r.raw_comp_le_left ..)

lemma solitary_rank {h} (hn : 0 ≤ h) (g : a.pair ⟶ a.desk h) :
    R.rankA.raw (a.solitary e (g ≫ a.leave h)) ≤ h / R.b := by
  let box : R.Rect := Box.single a.x.dir (track p a.s h)
  have rk : R.rankA.mat (R.rectW.obj box).proj = h / R.b := by
    rw [R.rankA_rectW,Box.volume_single,Box.ratio,mass_track,R.mass_ref,max_eq_left hn]
  exact (low R.rankA (a.tag e a.X).raw.iso (a.tag e _).raw.iso g.raw (a.leave h).raw).trans rk.le


lemma solitary_tight {I : Type} {B : Budget I} {S : I → Set ℝ} (A : I → Gate R p)
    (unit : ∀ i, ((A i).b:ℝ) = R.b)
    (supp : ∀ i, {(A i).q.x,(A i).q.y} ⊆ S i)
    (clean : R.plot.GoodOver B (fun i => 𝟙 (A i).pair))
    {g : ∀ i, (A i).pair ⟶ (A i).pair}
    (tame : R.plot.GoodOver B g) :
    Tight R B S (fun i => (A i).solitary (unit i) (g i)) := by
  obtain ⟨x,y⟩ := Odd.Assembly.good_label
    (fun i => (A i).tag (unit i) (A i).X) clean
  exact ⟨x.comp (tame.comp y), fun i j k => R.live.mono (supp i)
    (((A i).single (unit i) (g i)).raw_over j k)⟩


/-- Undo the two row readings. -/
def enter : a.pair ⟶ a.sheet a.d a.b :=
  (a.q.K R).map
    ((a.q.wx R).go (a.x.track_eq a.s).ge)
    ((a.q.wy R).go (a.y.track_eq 0).ge)

lemma enter_rows : a.enter ≫ a.rows a.d a.b = 𝟙 _ := by
  erw [enter,rows,← Kronecker.map_comp,rx,ry,
    Pane.go_read (R.binary_sWire _) (a.x.fits_track _ _).fits,
    Pane.go_read (R.binary_sWire _) (a.y.fits_track _ _).fits,
    Pane.read_τ (R.binary_sWire _),Pane.read_τ (R.binary_sWire _)]
  exact Kronecker.map_id ..


variable {h y : ℝ} (σ : a.Y ⟶ a.Y)

abbrev file : a.pair ⟶ a.pair :=
  (a.q.K R).map (𝟙 _) σ

/-- Behavior after X projection. -/
def Takes (m : a.pair ⟶ a.desk h) : Prop :=
  a.t.test.map (m ≫ a.leave h) ≫ a.xf =
    a.t.test.map (a.file σ) ≫ a.xf

variable (g : a.sheet a.d a.b ⟶ a.sheet h y)

/-- Read on Y, apply the shred. -/
def pawn : a.pair ⟶ a.desk h :=
  a.enter ≫ g ≫ (a.q.K R).map (𝟙 _) (a.ry y ≫ σ)

lemma pawn_leave :
    a.pawn σ g ≫ a.leave h =
      a.enter ≫ (g ≫ a.rows h y) ≫ a.file σ := by
  rw [pawn,assoc,assoc,assoc,leave,rows,file,← Kronecker.map_comp,
    ← Kronecker.map_comp,id_comp,comp_id,comp_id]

private lemma slide {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    {m : BiAdd A B C} {x : A} {y : B} {p : C} {e : m.obj x y ≅ p}
    (α : x ⟶ x) {β t : y ⟶ y} {z : p ⟶ p}
    (n : m.map (𝟙 _) t ≫ e.hom = e.hom ≫ z)
    (s : β ≫ t = t) :
    z ≫ e.inv ≫ m.map α (𝟙 _) =
      (e.inv ≫ m.map α β) ≫ m.map (𝟙 _) t := by
  rw [← cancel_epi e.hom, ← assoc, ← n, assoc,Iso.hom_inv_id_assoc,
    assoc, Iso.hom_inv_id_assoc,BiAdd.comp_map,BiAdd.comp_map,id_comp,comp_id,s,comp_id]


private lemma sweep {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {P Q : A} {T : B} {i : P ⟶ Q} {r s : Q ⟶ P}
    {z : P ⟶ P} {α β : F.obj P ⟶ T} {t : T ⟶ T}
    (row : i ≫ r = 𝟙 _) (cross : F.map s ≫ β = F.map r ≫ β)
    (eq : F.map z ≫ α = β ≫ t) :
    F.map (i ≫ s ≫ z) ≫ α = F.map z ≫ α := by
  rw [Functor.map_comp,Functor.map_comp,assoc,assoc,eq,
    ← assoc _ β,cross, assoc,← assoc, ← Functor.map_comp,
    row,CategoryTheory.Functor.map_id,id_comp]

lemma pawn_takes
    (support : a.β ≫ a.t.SY.breezeOver.map σ = a.t.SY.breezeOver.map σ)
    (cross : a.t.test.map (g ≫ a.rows h y) ≫ a.focus =
      a.t.test.map (a.rows a.d a.b) ≫ a.focus) :
    a.Takes σ (a.pawn σ g) := by
  have n := a.t.compare.naturality (𝟙 a.X) σ
  rw [CategoryTheory.Functor.map_id] at n
  have eq : a.t.test.map (a.file σ) ≫ a.xf =
      a.focus ≫ a.t.tensor.map (𝟙 _) (a.t.SY.breezeOver.map σ) :=
    slide a.α n support
  rw [Takes,pawn_leave]
  exact sweep (F := a.t.test) a.enter_rows cross eq

private lemma file_sum {ι : Type} [Fintype ι] (z : ι → (a.Y ⟶ a.Y))
    (hz : ∑ i, z i = 𝟙 _) :
    ∑ i, a.file (z i) = 𝟙 _ := by
  let F := (a.q.K R).biAdd.left a.X
  exact (F.map_sum z _).symm.trans ((congrArg F.map hz).trans (F.map_id _))

private lemma bcAdditive {A B : Type*} [Ring A] [Ring B]
    {S : Subring A} {T : Subring B}
    (φ : A →+* B) (H : ∀ x ∈ S, φ x ∈ T) :
    (RawOver.baseChange φ H).Additive := inferInstance

lemma wins_sum {ι : Type} [Fintype ι] (z : ι → (a.Y ⟶ a.Y))
    (hz : ∑ i, z i = 𝟙 _)
    (m : ι → (a.pair ⟶ a.desk h))
    (hm : ∀ i, a.Takes (z i) (m i)) :
    a.Wins ((∑ i, m i) ≫ a.leave h) := by
  have : a.t.test.Additive := bcAdditive _ _
  unfold Takes at hm
  rw [Wins,Preadditive.sum_comp,Functor.map_sum, Preadditive.sum_comp]
  simp_rw [hm]
  rw [← Preadditive.sum_comp, ← Functor.map_sum,a.file_sum z hz,
    CategoryTheory.Functor.map_id,id_comp]

end Gate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
