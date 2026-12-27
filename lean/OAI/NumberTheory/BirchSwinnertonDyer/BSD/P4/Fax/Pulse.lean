module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Prism

/-!
# The joint wire column from a pulse

At the sensor, there is a column on the modified wire restricting
both to

* the horizontal column at our finite pin, and
* the pulse column in Betti coordinates on the arch pin,

after precomposing each by restriction of the (scalar) wire to
the finite pin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.CategoryTheory CategoryTheory Category Preadditive
open P2 P3 SharedCat Seed Columns

variable {R : Realization} [R.World] {q : Nat.Primes}
variable (S : Sense R q Unit)

/-- Bare sheet at sensor. -/
abbrev blank : Page S := ⟨[]⟩

variable {S}

namespace Page
variable (a : Page S) (t : STw q Unit) (x : Wrd Unit)

lemma entry : (blank S).Edge a := S.restr_nil _

abbrev proj : (blank S).sec t x ⟶ a.sec t x :=
  (a.entry.turn t).hom x

lemma proj_def :
    a.proj t x = (Γmap (QSlot.π (S.X x) a.ps)).app t := by
  rw [← QSlot.π_res (S.X x) _ _ (a.entry x)]
  erw [proj, Turn.hom,QSlot.Step.hom_eq_res,QSlot.π_nil,id_comp]
  rfl

lemma read_sum {x y : Wrd Unit} {ι : Type} [Fintype ι] (f : ι → (a.slot x ⟶ a.slot y)) :
    a.read t (∑ i, f i) = ∑ i, a.read t (f i) := by
  simp [read]

end Page


abbrev front (S : Sense R q Unit) (D : Pole) :
    (lens S).obj ((wire S).obj D) ≅ (blank S).sec (τ q D) 1 :=
  S.breeze.app D

variable {D : Pole}

@[reassoc]
lemma read_flash {v} {A : Pane v} (h : File q A D) :
    (lens S).map (A.read (wire S) D) ≫ flash S A D =
      (front S D).hom ≫ (pad S A).proj (τ q D) 1 := by
  rw [Page.proj_def]
  exact S.breeze.read_flash h

namespace Msg
variable (m : Msg) (c : ℝ) (a : Page S) (t : STw q Unit)

@[reassoc]
lemma proj_tip (j) :
    (blank S).read t (m.tip (blank S) () c j) ≫ a.proj t (m.word () c) =
      a.proj t 1 ≫ a.read t (m.tip a () c j) :=
  (a.entry.turn_read t (tip_res ..)).symm

variable (S)

/-- Combination of effective columns. -/
def chorus {X} (g : m.shape → (X ⟶ (wire S).obj D)) :
    (lens S).obj X ⟶ (blank S).sec (τ q D) (m.word () c) :=
  ∑ j, ((lens S).map (g j) ≫ (front S D).hom ≫
    (blank S).read (τ q D) (m.tip (blank S) () c j))

variable {S m c}


lemma chorus_proj {X} (g : m.shape → (X ⟶ (wire S).obj D))
    {v} {A : Pane v} (h : File q A D) (c : ℝ) :
    chorus S m c g ≫ (pad S A).proj (τ q D) (m.word () c) =
      ∑ j, ((lens S).map (g j ≫ A.read (wire S) D) ≫ flash S A D ≫
        (pad S A).read (τ q D) (m.tip (pad S A) () c j)) := by
  simp only [chorus,sum_comp,assoc,proj_tip,Functor.map_comp,read_flash_assoc h]


lemma chorus_pin {P : Pane (.finite m.p)}
    (g : m.shape → ((P.obj (wire S)) ⟶ (wire S).obj D))
    (h : File q P D) (wf : (paneZone P).WFAt q)
    {d} (b : m.Paid d) (e : m.Ear (pad S P) ())
    (hf : ∀ j U (z : ℤ), (∀ x ∈ U, m.facet d j q S.n x = z) →
      Congruent (q.val ^ S.n)
        (g j ≫ P.read (wire S) D ≫ P.mask _ U) (z • P.mask _ U)) (c : ℝ) :
    chorus S m c g ≫ (pad S P).proj (τ q D) (m.word () c) =
      flash S P D ≫ (pad S P).read (τ q D) (m.send S _ () c d) := by
  rw [chorus_proj g h, ← assemble c b e, Page.read_sum, comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [flash_loupe_assoc S e wf b j h _ (fun U z k => by rw [assoc]; exact hf j U z k),
    Page.read_read]


variable (m c) (r : Cut ℝ)

abbrev crestOp (i : m.shape) := WOp.prismRow m.A () c r i
abbrev streamOp (i : m.shape) := WOp.prismCol m.A () c r i
abbrev crest (i : m.shape) : a.slot (m.word () c) ⟶ a.slot 1 :=
  (((m.crestOp c r i).eval S a.ps).relax (by simp [crestOp,WOp.prismRow])).nat
abbrev current (i : m.shape) : a.slot 1 ⟶ a.slot (m.word () c) :=
  (((m.streamOp c r i).eval S a.ps).relax (by simp [streamOp,WOp.prismCol])).nat

structure Flows : Prop where
  row (i) : (m.crestOp c r i).Heard S a.ps
  col (i) : (m.streamOp c r i).Heard S a.ps

namespace Flows
variable {m c r} {s z : ℝ}
variable (f : m.Flows c (pad S (archBand s z)) r)

private lemma fits : (paneZone (archBand s z)).Fits (.pin () arch r) := by
  obtain ⟨u,h⟩ := Raster.zone_fits s z
  exact ⟨u,h⟩

include f

lemma crest_visible (i) :
    Visible (paneZone (archBand s z)).Fits (m.crest c (pad S (archBand s z)) r i)
      ((m.crestOp c r i).testMat q S.n) :=
  .eval (f.row i) ((WOp.single_bettiPost _ _ _ _ _ _).fits fits) _


local notation "p" => pad S (archBand s z)

lemma current_visible (i) :
    Visible (paneZone (archBand s z)).Fits (m.current c p r i)
      ((m.streamOp c r i).testMat q S.n) :=
  .eval (f.col i) ((WOp.single_bettiPre _ _ _ _ _ _).fits fits) _

lemma sum_crest :
    ∑ i, (m.crest c p r i ≫ m.current c p r i) = 𝟙 _ := by
  have wf : (paneZone (archBand s z)).WFAt q :=
    ⟨by simp [arch],Raster.span s z, (Subtype.ext (Pane.band_depth ..)).le⟩
  refine Visible.eq (S.accurate_self wf)
    (Visible.sum (v := p) fun i => (f.crest_visible i).comp (f.current_visible i)) .id ?_
  intro g _
  let h := (ArchSector.ofRep (g ())).gal
  let φ := PadicInt.toZModPow («p» := q) S.n
  have e : (m.A.obj.act q h⁻¹).map φ * (m.A.obj.act q h).map φ = 1 := by
    rw [← Matrix.map_mul,← map_mul,inv_mul_cancel,map_one,Matrix.map_one] <;> simp
  change _ = (1 : Matrix m.shape m.shape _)
  refine Eq.trans ?_ e
  ext i j
  have card : Fintype.card (1 : Wrd Unit).ι = 1 := Fintype.card_unit
  simp [Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply,crestOp,streamOp,
    WOp.testMat,WOp.mat_prismRow,WOp.mat_prismCol,h,φ,card]

local notation "A₀" => archBand s z
local notation "raster" => Raster.mk m.A.obj q S.n

@[reassoc]
lemma crest_flash (h : File q A₀ D) (i j) :
    flash S A₀ D ≫ (p).read (τ q D) (m.tip p () c j) ≫ (p).read (τ q D) (m.crest c p r i) =
      (lens S).map ((raster).adj (wire S) A₀ true i j) ≫ flash S A₀ D := by
  let v := (m.tip_visible p () c j WZone.fits_glob).comp (f.crest_visible i)
  rw [Page.read_read, ← Sat.nat_ofNat (_ ≫ _)]
  refine Raster.flash_eq S m.A.obj S.n i j le_rfl h _ _ v ?_
  intro g
  rw [Matrix.mul_apply]
  simp [WOp.testMat,tipMatrix, Matrix.single, crestOp, WOp.mat_prismRow]


lemma chorus_crest (h : File q A₀ D)
    {X} (l : Stream m.A.obj (wire S) X s)
    (g : m.shape → (X ⟶ (wire S).obj D)) (hl : l.Lift D q S.n g)
    (i) :
    chorus S m c g ≫ (p).proj (τ q D) (m.word () c) ≫
        (p).read (τ q D) (m.crest c p r i) =
      (lens S).map (l.entry i z) ≫ flash S A₀ D := by
  rw [← assoc, chorus_proj g h,
    (raster).chow (R.binary_sWire S.dir) (lens S) D l g hl (S.charBoundObj _) i,
    Functor.map_sum,sum_comp,sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [assoc,assoc,f.crest_flash h, ← assoc, ← Functor.map_comp,assoc]

lemma chorus_arch (h : File q A₀ D)
    {X} (l : Stream m.A.obj (wire S) X s)
    (g : m.shape → (X ⟶ (wire S).obj D)) (hl : l.Lift D q S.n g) :
    chorus S m c g ≫ (p).proj (τ q D) (m.word () c) =
      ∑ i, ((lens S).map (l.entry i z) ≫ flash S A₀ D ≫
        (p).read (τ q D) (m.current c p r i)) := by
  rw [← comp_id ((p).proj ..), ← (p).read_id, ← f.sum_crest,Page.read_sum,comp_sum,comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Page.read_read, ← assoc ((p).proj ..), ← assoc,f.chorus_crest h l g hl,assoc]

end Flows
end Msg

/-- Draw on the sensor the pulse component for the arch pane. -/
def draw (S : Sense R q Unit) (z : Cut (STw q Unit)) {t} (et : t = τ q D)
    {A : Pane arch}
    (f : (wire S).obj D ⟶ A.obj (wire S)) :
    (blank S).sec t 1 ⟶ (⟨[z]⟩ : Page S).sec t 1 := by
  subst t
  exact (front S D).inv ≫ (lens S).map f ≫ S.breeze.flash A D z

namespace Msg

variable (m : Msg) (a w : Page S) (t : STw q Unit) (c : ℝ) (r : Cut ℝ)

abbrev horn (g : m.shape → ((blank S).sec t 1 ⟶ a.sec t 1)) :=
  ∑ i, (g i ≫ a.read t (m.current c a r i))

abbrev want (d : ℕ) :=
  w.proj t 1 ≫ w.read t (m.send S w.ps () c d)

/-- Pulse reception condition through a wire. -/
def InRange (g : m.shape → ((blank S).sec t 1 ⟶ a.sec t 1)) (d : ℕ) :=
  ∃ f, f ≫ a.proj t _ = m.horn a t c r g ∧ f ≫ w.proj t _ = m.want w t c d

variable {m w t c r} {s z : ℝ} {l : ℝ} {d : ℕ}

lemma pulse
    {u v : Cut (STw q Unit)}
    (b : m.Paid d) (e : m.Ear (⟨[v]⟩ : Page S) ())
    (f : m.Flows c (⟨[u]⟩ : Page S) r)
    (ha : (archBand s z).Filed (τ q) D u)
    (hp : (pin m.p l).Filed (τ q) D v) (et : t = τ q D)
    (o : Stream m.A.obj (wire S) ((pin m.p l).obj (wire S)) s)
    (ho : o.Feeds D PhasePlace.transport q S.n (m.traceVec d q S.n)) :
    m.InRange (⟨[u]⟩ : Page S) ⟨[v]⟩ t c r
      (fun i => draw S u et ((pin m.p l).read _ D ≫ o.entry i z)) d := by
  subst t
  let P := pin m.p l
  have h₁ : u = mark q (archBand s z) :=
    ha.eq.trans (STw.ofTT_cut_pinCut q () _)
  have h₂ : v = mark q P := hp.eq.trans (STw.ofTT_cut_pinCut q () _)
  subst u v
  have wf : (paneZone P).WFAt q := by
    refine ⟨by simpa using e.ne.symm,⟨_,posPart_nonneg _⟩,(Subtype.ext (Pane.band_depth ..)).le⟩
  obtain ⟨g,hg,meet⟩ := ho
  refine ⟨(front S D).inv ≫ (lens S).map (P.read _ D) ≫ chorus S m c g,?_,?_⟩
  · rw [assoc,assoc,f.chorus_arch ha o g hg,comp_sum,comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [draw,Functor.map_comp, assoc]
    rfl

  · rw [assoc,assoc, chorus_pin g hp wf b e, read_flash_assoc hp,(front S D).inv_hom_id_assoc]
    intro j U z k
    exact meet U j z fun x hx => (m.facet_eq ..).symm.trans (k x hx)

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
