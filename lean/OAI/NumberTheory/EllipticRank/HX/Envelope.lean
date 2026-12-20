module
public import OAI.NumberTheory.EllipticRank.HX.SectorOps
public import OAI.NumberTheory.EllipticRank.HX.Biprod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj.Sector
variable {V W : C.Obj}

/-- Encode a pair as one cut. -/
def envelope (x : V.Sector) := x.lo.prod x.hi

/-- Left adjoint and retraction to `envelope`. -/
def openAt (U : (V ×ₕ V).Sub) : V.Sector :=
  ⟨(Hom.fst _ _).image U, (Hom.fst _ _).image U ⊔ (Hom.snd _ _).image U,le_sup_left⟩

@[legal] theorem legal_envelope : Legal (@envelope G kx C) := by unfold envelope; legal
@[legal] theorem legal_openAt : Legal (@openAt G kx C) := by unfold openAt; legal

theorem openAt_mono : Monotone (openAt (V := V)) :=
  fun _ _ h => ⟨Hom.image_mono _ h,sup_le_sup (Hom.image_mono _ h) (Hom.image_mono _ h)⟩

theorem sub_envelope (U : (V ×ₕ V).Sub) : U ≤ (openAt U).envelope := by
  intro s z hz
  simp only [envelope,openAt,Sub.mem_prod]
  exact ⟨Hom.mem_image.mpr ⟨z,hz,by simp⟩, Sub.mem_sup.mpr
    ⟨0,Sub.zero_mem _,_,Hom.mem_image.mpr ⟨z,hz,by simp⟩,zero_add _⟩⟩

@[simp] theorem open_envelope (x : V.Sector) : openAt x.envelope = x := by
  have a : (Hom.fst _ _).image x.envelope = x.lo := by
    ext v; simp [envelope,hx_mem,El.exists_pair]
  have b : (Hom.snd _ _).image x.envelope = x.hi := by
    ext v; simp [envelope,hx_mem,El.exists_pair]
  unfold openAt
  exact Sector.ext a (show _ ⊔ _ = _ by rw [a,b,sup_eq_right.mpr x.le])

theorem envelope_le_iff {x y : V.Sector} :
    x.envelope ≤ y.envelope ↔ x ≤ y := by
  constructor
  · intro h; simpa using openAt_mono h
  · rintro ⟨a,b⟩ s z hz
    simp only [envelope,Sub.mem_prod] at *
    exact ⟨a hz.1,b hz.2⟩

theorem le_envelope {U : (V ×ₕ V).Sub} {x : V.Sector} :
    U ≤ x.envelope ↔ openAt U ≤ x :=
  ⟨fun h => by simpa using openAt_mono h,
    fun h => (sub_envelope U).trans (envelope_le_iff.mpr h)⟩

theorem envelope_inf (x y : V.Sector) :
    (x ⊓ y).envelope = x.envelope ⊓ y.envelope := by
  apply eq_of_forall_le_iff; simp [le_envelope]

theorem envelope_sup (x y : V.Sector) :
    (x ⊔ y).envelope = x.envelope ⊔ y.envelope := by
  refine le_antisymm ?_ (sup_le (envelope_le_iff.mpr le_sup_left) (envelope_le_iff.mpr le_sup_right))
  intro s z hz
  rw [envelope,Sub.mem_prod,lo_sup,hi_sup,Sub.mem_sup,Sub.mem_sup] at hz
  obtain ⟨⟨a,ha,b,hb,e⟩,⟨c,hc,d,hd,f⟩⟩ := hz
  exact Sub.mem_sup.mpr ⟨a.pair c,by simp [envelope,ha,hc], b.pair d,by simp [envelope,hb,hd],
    by ext <;> simp [e,f]⟩

theorem envelope_preimage (y : W.Sector) (f : V ⟶ₕ W) :
    (y.preimage f).envelope = (f.prod f).preimage y.envelope := by
  ext; simp [envelope]

theorem envelope_image (x : V.Sector) (f : V ⟶ₕ W) :
    (x.image f).envelope = (f.prod f).image x.envelope := by
  ext z
  simp only [envelope,Sub.mem_prod,lo_image,hi_image,Hom.mem_image,Hom.prod_apply]
  constructor
  · rintro ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
    exact ⟨a.pair b,by simp [ha,hb],by simp [e,d]⟩
  · rintro ⟨y,⟨a,b⟩,rfl⟩
    exact ⟨⟨_,a,by simp⟩,⟨_,b,by simp⟩⟩

theorem envelope_pow [G.Small I] (x : V.Sector) :
    (V.prodPow V I).hom.image (x.envelope.pow I) = (x.pow I).envelope := by
  ext z
  rw [Iso.mem_image,Sub.mem_pi]
  unfold envelope
  rw [Sub.mem_prod,lo_pow,hi_pow,Sub.mem_pi,Sub.mem_pi]
  simp [forall_and]
