module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Raw families calibrated on a plot

`L.Shows b S f`, `L.ShowsObj b S X`: a raw family of arrows, resp.
projectives, is supported and good (in its actual matrices).
`hx.vp` for `hx : L.ShowsObj b S X` gives the concrete VP,
`hf.hom hx hy` similarly. Strict behavior of raw and under pullback.
Use `hf.arrow` for arrows to/from other (tautologically licensed) VP.

Useful for statements about global constants (where one can choose
uniformly good presentations), to phrase tameness in families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

variable {R R' : Type*} [Ring R] [Ring R'] {I J : Type}

namespace Plot

/-- Supported, good in actual raw matrices. -/
structure Shows (L : Plot R) (b : Budget I) (S : I → Subring R)
    {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) : Prop where
  over (i : I) : (f i).over (S i)
  good : L.Good b (VP.matrices f)

/-- Supported, good in actual raw presentations. -/
structure ShowsObj (L : Plot R) (b : Budget I) (S : I → Subring R)
    (X : I → Raw R) : Prop where
  over (i : I) : (X i).over (S i)
  good : L.Good b (VP.pmatrix X)

variable {L : Plot R} {b : Budget I} {S : I → Subring R}
    {X Y Z : I → Raw R} {f : ∀ i, X i ⟶ Y i}

lemma shows_id_iff : L.Shows b S (fun i => 𝟙 (X i)) ↔ L.ShowsObj b S X :=
  ⟨fun h => ⟨h.over, h.good⟩, fun h => ⟨h.over, h.good⟩⟩

lemma ShowsObj.id (hx : L.ShowsObj b S X) :
    L.Shows b S (fun i => 𝟙 (X i)) := shows_id_iff.mpr hx

namespace Shows

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : L.Shows b S f) (hg : L.Shows b S g) :
    L.Shows b S (fun i => f i ≫ g i) :=
  ⟨fun i => (hf.over i).comp (hg.over i), hg.good.mul hf.good⟩

lemma zero (hx : b.Fits fun i => (X i).shape) (hy : b.Fits fun i => (Y i).shape) :
    L.Shows b S (fun i => (0 : X i ⟶ Y i)) :=
  ⟨fun _ => .zero, .zero hy hx⟩

variable {g : ∀ i, X i ⟶ Y i}

lemma congr (hf : L.Shows b S f) (h : ∀ i, f i = g i) : L.Shows b S g :=
  funext h ▸ hf

lemma add (hf : L.Shows b S f) (hg : L.Shows b S g) :
    L.Shows b S (fun i => f i + g i) :=
  ⟨fun i => (hf.over i).add (hg.over i), hf.good.add hg.good⟩

lemma sub (hf : L.Shows b S f) (hg : L.Shows b S g) :
    L.Shows b S (fun i => f i - g i) :=
  ⟨fun i => (hf.over i).sub (hg.over i), hf.good.sub hg.good⟩

lemma neg (hf : L.Shows b S f) :
    L.Shows b S (fun i => - f i) :=
  ⟨fun i => (hf.over i).neg, hf.good.neg⟩

lemma pull (hf : L.Shows b S f) (r : J → I) {c} {T}
    (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j) :
    L.Shows c T (fun j => f (r j)) :=
  ⟨fun j => Proj.Hom.overMono (hS j) (hf.over _), hf.good.reindex r le⟩

lemma reindex (hf : L.Shows b S f) (r : J → I) :
    L.Shows (b.comp r) (fun j => S (r j)) (fun j => f (r j)) :=
  hf.pull r .rfl fun _ => le_rfl

lemma enlarge (hf : L.Shows b S f) {T} (le : S ≤ T) :
    L.Shows b T f :=
  hf.pull id .rfl le

lemma mono (hf : L.Shows b S f) {c} (h : b.Le c) :
    L.Shows c S f :=
  hf.pull id h fun _ => le_rfl

lemma map (hf : L.Shows b S f) {L' : Plot R'} (F : PlotHom L L') {S' : I → Subring R'}
    (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i) :
    L'.Shows b S' (fun i => (Raw.baseChange F.f).map (f i)) :=
  ⟨fun i j k => hs _ _ (hf.over i j k), F.map_good hf.good⟩

lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, L.Shows (b.comp Subtype.val) (fun i => S i) (fun i : A k => f i)) :
    L.Shows b S f :=
  ⟨fun i => (h _).over ⟨i,(hc i).choose_spec⟩, .cover A hc fun k => (h k).good⟩

end Shows

namespace ShowsObj

variable (hx : L.ShowsObj b S X)
include hx

lemma congr (h : ∀ i, X i = Y i) : L.ShowsObj b S Y :=
  funext h ▸ hx

lemma fits : b.Fits fun i => (X i).shape := hx.good.row

lemma pull (r : J → I) {c} {T} (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j) :
    L.ShowsObj c T (fun j => X (r j)) :=
  shows_id_iff.mp (hx.id.pull r le hS)

lemma reindex (r : J → I) :
    L.ShowsObj (b.comp r) (fun j => S (r j)) (fun j => X (r j)) :=
  hx.pull r .rfl fun _ => le_rfl

lemma enlarge {T} (le : S ≤ T) :
    L.ShowsObj b T X := hx.pull _ .rfl le

lemma mono {c} (h : b.Le c) :
    L.ShowsObj c S X := hx.pull _ h fun _ => le_rfl

lemma map {L' : Plot R'} (F : PlotHom L L') {S' : I → Subring R'}
    (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i) :
    L'.ShowsObj b S' (fun i => (Raw.baseChange F.f).obj (X i)) :=
  ⟨fun i j k => hs _ _ (hx.over i j k), F.map_good hx.good⟩

omit hx in
lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, L.ShowsObj (b.comp Subtype.val) (fun i => S i) (fun i : A k => X i)) :
    L.ShowsObj b S X :=
  shows_id_iff.mp (.cover A hc fun k => (h k).id)

@[instance_reducible]
def vp : VP L b S := VP.concrete X hx.over hx.good

lemma concrete : hx.vp.IsConcrete := rfl

@[simp] lemma raw_vp : hx.vp.raw = X := rfl

lemma vp_pull (r : J → I) {c} {T : J → Subring R} (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j) :
    (hx.pull r le hS).vp = (VP.pull r le hS).obj hx.vp := rfl

end ShowsObj

end Plot

variable {L : Plot R} {b : Budget I} {S : I → Subring R}

lemma VP.IsConcrete.shows {X : VP L b S} (hx : X.IsConcrete) :
    L.ShowsObj b S X.raw := ⟨X.over, hx.good⟩

lemma Plot.ShowsObj.standard {m} (h : b.Fits m) :
    L.ShowsObj b S (fun i => Log.standard R (m i)) :=
  (VP.free_isConcrete (L:=L) (S:=S) m h).shows

section
variable {X Y : VP L b S} (hx : X.IsConcrete) (hy : Y.IsConcrete)

lemma VP.Hom.shows (f : X ⟶ Y) (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    L.Shows b S f.raw :=
  ⟨f.over, (VP.good_iff_concrete hx hy _).mp f.good⟩

def Plot.Shows.arrow {f : ∀ i, X.raw i ⟶ Y.raw i} (hf : L.Shows b S f)
    (hx : X.IsConcrete) (hy : Y.IsConcrete) : X ⟶ Y :=
  ⟨f, hf.over, (VP.good_iff_concrete hx hy _).mpr hf.good⟩

@[simp] lemma Plot.Shows.raw_arrow {f : ∀ i, X.raw i ⟶ Y.raw i} (hf : L.Shows b S f) :
    (hf.arrow hx hy).raw = f := rfl

end

namespace Plot

variable {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

def Shows.hom (hf : L.Shows b S f) (hx : L.ShowsObj b S X) (hy : L.ShowsObj b S Y) :
    hx.vp ⟶ hy.vp :=
  hf.arrow hx.concrete hy.concrete

@[simp] lemma Shows.raw_hom (hf : L.Shows b S f)
    (hx : L.ShowsObj b S X) (hy : L.ShowsObj b S Y) :
    (hf.hom hx hy).raw = f := rfl

@[instance_reducible]
def ShowsObj.lift (hx : L.ShowsObj b S X) (i : I) : RawOver (S i) :=
  RawOver.lift _ (hx.over i)

def Shows.lift (hf : L.Shows b S f) (hx : L.ShowsObj b S X) (hy : L.ShowsObj b S Y) (i : I) :
    hx.lift i ⟶ hy.lift i :=
  RawOver.liftHom _ (hf.over i)

section Tensor

variable {T U : I → Subring R} (h : ∀ i, Cross (S i) (T i) (U i))

lemma ShowsObj.tensor (hx : L.ShowsObj b S X) (hy : L.ShowsObj b T Y) :
    L.ShowsObj b U (fun i => ((h i).kron.obj (hx.lift i) (hy.lift i)).raw) :=
  ⟨fun _ => Proj.raw_over _, hx.good.kron hy.good⟩

lemma Shows.tensor {V W : I → Raw R} {g : ∀ i, V i ⟶ W i}
    (hf : L.Shows b S f) (hg : L.Shows b T g)
    (hx : L.ShowsObj b S X) (hy : L.ShowsObj b S Y)
    (hv : L.ShowsObj b T V) (hw : L.ShowsObj b T W) :
    L.Shows b U (fun i => ((h i).kron.map (hf.lift hx hy i) (hg.lift hv hw i)).raw) :=
  ⟨fun _ => Proj.Hom.raw_over _, hf.good.kron hg.good⟩

end Tensor

end Plot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
