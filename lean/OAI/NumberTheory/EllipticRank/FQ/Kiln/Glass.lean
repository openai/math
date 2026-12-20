module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pair
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Smelt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX
namespace Batch

private theorem lock_invoice {F : Frame} {a : Shape F.g}
    (x : Bundle F.C.tokens a) (v : V F)
    (t : Test (F.K.ports v) a.Label) (ht : t.Bounded (hurdle F v)) (w) :
    (Kiln.glass x v t).invoice w =
      (F.reader.table w).fare v (.tap x.ctx (hurdle F v) _root_.id) -
      (F.reader.table w).fare v (⟨0,t⟩ : Tape x.ctx _) := by
  simp [Kiln.glass,Mold.invoice,Mold.lock,Mold.stamp]
  congr 1
  have h : t ≤ Test.exact (hurdle F v) _root_.id := by
    rw [← Test.pull_id t]; exact ht.pull_le (Test.exact_le.mp le_rfl)
  exact le_antisymm
    ((F.reader.blanket w).mono x.ctx v (add_le_add le_rfl (Test.add_le.mpr ⟨h,le_rfl⟩)))
    ((F.reader.blanket w).mono x.ctx v (add_le_add le_rfl (Test.add_le.mp le_rfl).2))

variable (x : Batch a) (ω : Oracle.Eye) (i : z.loc)

/-- Glass principle. The price of the glass test is codimension. -/
private theorem glass_reads (h : x.Ready) {m : Scene (hot z i) a} {U} (s : Shows (ω:=ω) m U)
    (r : Reel x.stage (hot z i))
    (e : ★[D := z.D](m = Kiln.glass x (some i) r.t ∧ r.s = 0 ∧ r.t.Bounded D)) :
    Reads z ω r.reader ((x.pane ω (hot z i) h).dim - U.dim) := by
  have l := (x.image_record ω (hot z i) h (HX.Knobs.id a)).reads
  rw [Zone.image_id] at l
  convert (l.sub s.reads) using 1
  fqstd with e
  obtain ⟨rfl,d,t⟩ := e
  funext w
  rw [Pi.sub_apply,lock_invoice _ _ _ t]
  rw [← d]
  exact (sub_sub_cancel _ _).symm

/-- Local bar formula via depiction for lost length. -/
theorem pane_roll (h : x.Ready) (d : Tick z.G) :
    ((x.pane ω (hot z i) h).roll (z.G.res d.val)).dim =
      max (z.G.res z.D - z.G.res d.val) 0 * x.rate ω := by
  let f := x.scan (HX.Knobs.id a)
  have s := (depicts_lost ω (hot z i) h.sings d).shows
  rw [Lab.zone_lost] at s
  have mD : z.G.Mod z.D := by trop
  calc
    _ = (f.tap (hot z i) (z.D - d.val)).fare ω := by
      rw [Motor.roll_eq_push,d.rank]
      exact (Reel.Reads_fare _ (x.glass_reads ω i h s _ (by
        std_named [nn := d.nonneg]
        exact ⟨rfl,rfl, Test.bounded_exact.mpr (sub_le_self _ nn)⟩))).symm
    _ = _ := by
      rw [f.step_like ω h (by standardize; exact fun _ _ => _root_.id) _ (mD.sub d.mod),
        Scale.res_max (mD.sub d.mod) z.G.mod_zero, Scale.res_sub mD d.mod,Scale.res_zero]

variable {r : z.Voices a}

@[internal] def torch (t : z.Cmd r) : Reel x.stage (hot z i) :=
  ★(⟨0,Kiln.melted r t i 0⟩)

variable {t : z.Cmd r}

/-- Colength by command price. -/
theorem molten_reads (h : x.Clear r) (ht : z.Valid t) :
    Reads z ω (x.torch i t).reader
      ((x.pane ω (hot z i) h.1).dim - (x.molten ω i h.sings t ht).dim) := by
  apply x.glass_reads ω i h.1 (x.depicts_smelt _ _ h.sings ht).shows
  fqstd with ht
  simp [Kiln.melted]
  simpa using (ht i).2.1.shift F.depth

theorem molten_sub (h : x.Clear r) (ht : z.Valid t) :
    x.molten ω i h.sings t ht ≤ x.pane ω (hot z i) h.1 := by
  simpa only [zone_rawPlan _ _ x h.1] using x.molten_le ω i h.sings ht

theorem molten_wait (h : x.Clear r) (ht : z.Valid t) (d : Tick z.G) :
    x.molten ω i h.sings _ (ht.waitCmd d.nonneg) =
      (x.pane ω (hot z i) h.1).rollPre (z.G.res d.val) (x.molten ω i h.sings t ht) := by
  rw [molten_pre,zone_rawPlan _ _ x h.1]

theorem molten_empty (h : x.Clear r) (ht : z.Valid t) (e : ★(t i = 0)) :
    x.molten ω i h.sings t ht = x.pane ω (hot z i) h.1 := by
  have s := (x.depicts_smelt ω i h.sings ht).shows
  have l : x.charm t i = x.scene (hot z i) := by
    standardize with e; simp [Kiln.melted,e]
  rw [l] at s; exact s.eq (x.shows _ _ h.1)

/-- Tap gives kernel (same depiction). -/
theorem molten_exact (h : x.Clear r) (ht : z.Valid t) (f : z.sig.Arr a b)
    (e : ★[F := z.f](t i = F.tap r f i)) :
    x.molten ω i h.sings t ht = (x.pane ω (hot z i) h.1).ker f := by
  have s := (x.depicts_smelt ω i h.sings ht).shows
  have l : x.charm t i = (x.scene (hot z i)).ker f := by
    standardize with e
    simp [Kiln.melted,e,Frame.tap,Function.comp_def,Voice.cast_code,Mold.ker,Mold.stamp,Kiln.glass]
    rfl
  rw [l] at s; exact s.eq ((x.shows _ _ h.1).ker _)

open Classical in
theorem molten_blind (h : x.Clear r) (mask : IPred z.loc) :
    x.molten ω i h.sings _ (Input.valid_blind mask) =
      if i ∈ mask then ⊥ else x.pane ω (hot z i) h.1 := by
  split_ifs with e
  · rw [x.molten_exact _ _ h _ (HX.Knobs.id a)]
    · have h := (x.pane ω (hot z i) h.1).dim_ker_add_image (HX.Knobs.id a)
      simpa using h
    standardize with e; simp [Frame.blind,e,Frame.tap]
  · exact x.molten_empty _ _ h _ (by standardize with e; simp [Frame.blind,e])

theorem molten_stereo {s : z.Voices b} {y : Batch b}
    (h : x.Clear r) (k : y.Clear s) {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    (x.pair y).molten ω i (h.pair k).sings _ (ht.stereo hu) =
      (x.molten ω i h.sings t ht).prod (y.molten ω i k.sings u hu) := by
  refine Shows.eq (((x.pair y).depicts_smelt ω i (h.pair k).sings (ht.stereo hu)).shows.same ?_)
    ((x.depicts_smelt ω i h.sings ht).shows.prod (y.depicts_smelt ω i k.sings hu).shows)
  standardize
  refine ⟨x.prodView y,by rintro (_|_) <;> rfl,?_,fun _ => rfl⟩
  simp [Kiln.glass,Mold.pair,Block.prod,Kiln.melted,Frame.stereo]
  exact .refl _
