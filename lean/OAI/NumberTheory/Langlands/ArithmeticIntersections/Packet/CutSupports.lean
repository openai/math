module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone

/-!
# Support and apartness under cut operations

Suffix `K` means Cut output; `I` means Ivl output. For `Apart`, as usual,
operate on right argument.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {Z : Type*} [MulAction Sym Z] {z : Z}

section
variable {A B C D E : Type*} [SMul Sym A] [SMul Sym B] [SMul Sym C] [SMul Sym D] [SMul Sym E]
    {a : A} {b : B} {c : C} {d : D} {e : E}

private theorem two (ha : Apart z a) (hb : Apart z b)
    (h : ∀ {s}, Supports s a → Supports s b → Supports s e) :
    Apart z e :=
  (ha.prod hb).mono fun _ _ k => h (supports_prod.mp k).1 (supports_prod.mp k).2

private theorem four (ha : Apart z a) (hb : Apart z b) (hc : Apart z c) (hd : Apart z d)
    (h : ∀ {s}, Supports s a → Supports s b → Supports s c → Supports s d → Supports s e) :
    Apart z e :=
  two (ha.prod hb) (hc.prod hd) fun k l =>
    h (supports_prod.mp k).1 (supports_prod.mp k).2 (supports_prod.mp l).1 (supports_prod.mp l).2

end

variable {s : Set Wire}
variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}
variable {X Y R V : Cut S} {I J K : Ivl S}

namespace Supports

theorem supK (hX : Supports s X) (hY : Supports s Y) : Supports s (X ⊔ Y) :=
  fun g hg => by rw [Cut.smul_sup, hX g hg, hY g hg]

theorem infK (hX : Supports s X) (hY : Supports s Y) : Supports s (X ⊓ Y) :=
  fun g hg => by rw [Cut.smul_inf, hX g hg, hY g hg]

theorem prodK (hX : Supports s X) (hY : Supports s Y) : Supports s (X.prod Y) :=
  fun g hg => by rw [Cut.smul_prod, hX g hg, hY g hg]

theorem diagK (hX : Supports s X) : Supports s (X.diag) :=
  fun g hg => by rw [Cut.smul_diag, hX g hg]

theorem seqK (hR : Supports s R) (hV : Supports s V) : Supports s (R ≫ₖ V) :=
  fun g hg => by rw [Cut.smul_seq, hR g hg, hV g hg]

theorem imageK (hR : Supports s R) (hX : Supports s X) : Supports s (R.image X) :=
  fun g hg => by rw [Cut.smul_image, hR g hg, hX g hg]

theorem domK (hR : Supports s R) : Supports s (R.dom) :=
  fun g hg => by rw [Cut.smul_dom, hR g hg]

theorem ranK (hR : Supports s R) : Supports s (R.ran) :=
  fun g hg => by rw [Cut.smul_ran, hR g hg]

theorem kerK (hR : Supports s R) : Supports s (R.ker) :=
  fun g hg => by rw [Cut.smul_ker, hR g hg]

theorem mulValK (hR : Supports s R) : Supports s (R.mulVal) :=
  fun g hg => by rw [Cut.smul_mulVal, hR g hg]

theorem revK (hR : Supports s R) : Supports s (R.rev) :=
  fun g hg => by rw [Cut.smul_rev, hR g hg]

theorem addK (hR : Supports s R) (hV : Supports s V) : Supports s (R + V) :=
  fun g hg => by rw [Cut.smul_add, hR g hg, hV g hg]

theorem negK (hR : Supports s R) : Supports s (-R) :=
  fun g hg => by rw [Cut.smul_neg, hR g hg]

theorem subK (hR : Supports s R) (hV : Supports s V) : Supports s (R - V) :=
  fun g hg => by rw [Cut.smul_sub, hR g hg, hV g hg]

theorem tensorK (hX : Supports s X) (hY : Supports s Y) : Supports s (X ⊗ᵤ Y) :=
  fun g hg => by rw [Cut.smul_tensor, hX g hg, hY g hg]

theorem identK (hI : Supports s I) : Supports s (I.ident) :=
  fun g hg => by rw [Cut.smul_ident, hI g hg]

theorem zeroK (hI : Supports s I) (hJ : Supports s J) : Supports s (I.zero J) :=
  fun g hg => by rw [Cut.smul_zero, hI g hg, hJ g hg]

theorem clampK (hI : Supports s I) (hX : Supports s X) : Supports s (I.clamp X) :=
  fun g hg => by rw [Cut.smul_clamp, hI g hg, hX g hg]

theorem rectK (hI : Supports s I) (hJ : Supports s J) (hX : Supports s X) (hY : Supports s Y) :
    Supports s (I.rect J X Y) :=
  fun g hg => by rw [Cut.smul_rect, hI g hg, hJ g hg, hX g hg, hY g hg]

theorem corectK (hI : Supports s I) (hJ : Supports s J) (hX : Supports s X) (hY : Supports s Y) :
    Supports s (I.corect J X Y) :=
  fun g hg => by rw [Cut.smul_corect, hI g hg, hJ g hg, hX g hg, hY g hg]

theorem wkK (hI : Supports s I) (hJ : Supports s J) (hR : Supports s R) (hK : Supports s K) :
    Supports s (I.wk J R K) :=
  fun g hg => by rw [Cut.smul_wk, hI g hg, hJ g hg, hR g hg, hK g hg]

theorem ivlI (hX : Supports s X) : Supports s (X.ivl) :=
  fun g hg => by rw [Ivl.smul_ivl, hX g hg]

theorem prodI (hI : Supports s I) (hJ : Supports s J) : Supports s (I.prod J) :=
  fun g hg => by rw [Ivl.smul_prod, hI g hg, hJ g hg]

theorem subI (hI : Supports s I) (hX : Supports s X) : Supports s (I.sub X) :=
  fun g hg => by rw [Ivl.smul_sub, hI g hg, hX g hg]

theorem quotI (hI : Supports s I) (hX : Supports s X) : Supports s (I.quot X) :=
  fun g hg => by rw [Ivl.smul_quot, hI g hg, hX g hg]

theorem tensorI (hI : Supports s I) (hJ : Supports s J) : Supports s (I ⊗ᵥ J) :=
  fun g hg => by rw [Ivl.smul_tensor, hI g hg, hJ g hg]

end Supports

namespace Apart

theorem supK (hX : Apart z X) (hY : Apart z Y) : Apart z (X ⊔ Y) :=
  two hX hY Supports.supK

theorem infK (hX : Apart z X) (hY : Apart z Y) : Apart z (X ⊓ Y) :=
  two hX hY Supports.infK

theorem prodK (hX : Apart z X) (hY : Apart z Y) : Apart z (X.prod Y) :=
  two hX hY Supports.prodK

theorem diagK (hX : Apart z X) : Apart z (X.diag) :=
  hX.mono fun _ _ => Supports.diagK

theorem seqK (hR : Apart z R) (hV : Apart z V) : Apart z (R ≫ₖ V) :=
  two hR hV Supports.seqK

theorem imageK (hR : Apart z R) (hX : Apart z X) : Apart z (R.image X) :=
  two hR hX Supports.imageK

theorem domK (hR : Apart z R) : Apart z (R.dom) :=
  hR.mono fun _ _ => Supports.domK

theorem ranK (hR : Apart z R) : Apart z (R.ran) :=
  hR.mono fun _ _ => Supports.ranK

theorem kerK (hR : Apart z R) : Apart z (R.ker) :=
  hR.mono fun _ _ => Supports.kerK

theorem mulValK (hR : Apart z R) : Apart z (R.mulVal) :=
  hR.mono fun _ _ => Supports.mulValK

theorem revK (hR : Apart z R) : Apart z (R.rev) :=
  hR.mono fun _ _ => Supports.revK

theorem addK (hR : Apart z R) (hV : Apart z V) : Apart z (R + V) :=
  two hR hV Supports.addK

theorem negK (hR : Apart z R) : Apart z (-R) :=
  hR.mono fun _ _ => Supports.negK

theorem subK (hR : Apart z R) (hV : Apart z V) : Apart z (R - V) :=
  two hR hV Supports.subK

theorem tensorK (hX : Apart z X) (hY : Apart z Y) : Apart z (X ⊗ᵤ Y) :=
  two hX hY Supports.tensorK

theorem identK (hI : Apart z I) : Apart z (I.ident) :=
  hI.mono fun _ _ => Supports.identK

theorem zeroK (hI : Apart z I) (hJ : Apart z J) : Apart z (I.zero J) :=
  two hI hJ Supports.zeroK

theorem clampK (hI : Apart z I) (hX : Apart z X) : Apart z (I.clamp X) :=
  two hI hX Supports.clampK

theorem rectK (hI : Apart z I) (hJ : Apart z J) (hX : Apart z X) (hY : Apart z Y) :
    Apart z (I.rect J X Y) :=
  four hI hJ hX hY Supports.rectK

theorem corectK (hI : Apart z I) (hJ : Apart z J) (hX : Apart z X) (hY : Apart z Y) :
    Apart z (I.corect J X Y) :=
  four hI hJ hX hY Supports.corectK

theorem wkK (hI : Apart z I) (hJ : Apart z J) (hR : Apart z R) (hK : Apart z K) :
    Apart z (I.wk J R K) :=
  four hI hJ hR hK Supports.wkK

theorem ivlI (hX : Apart z X) : Apart z (X.ivl) :=
  hX.mono fun _ _ => Supports.ivlI

theorem prodI (hI : Apart z I) (hJ : Apart z J) : Apart z (I.prod J) :=
  two hI hJ Supports.prodI

theorem subI (hI : Apart z I) (hX : Apart z X) : Apart z (I.sub X) :=
  two hI hX Supports.subI

theorem quotI (hI : Apart z I) (hX : Apart z X) : Apart z (I.quot X) :=
  two hI hX Supports.quotI

theorem tensorI (hI : Apart z I) (hJ : Apart z J) : Apart z (I ⊗ᵥ J) :=
  two hI hJ Supports.tensorI

end Apart

theorem Supports.loK (h : Supports s I) : Supports s I.lo := (I.supports_iff.mp h).1
theorem Supports.hiK (h : Supports s I) : Supports s I.hi := (I.supports_iff.mp h).2

theorem Apart.loK (h : Apart z I) : Apart z I.lo := h.map Ivl.lo fun _ => rfl
theorem Apart.hiK (h : Apart z I) : Apart z I.hi := h.map Ivl.hi fun _ => rfl

theorem Ivl.apart_iff : Apart z I ↔ Apart z I.lo ∧ Apart z I.hi :=
  ⟨fun h => ⟨h.loK,h.hiK⟩, fun ⟨hl,hu⟩ => two hl hu fun a b => I.supports_iff.mpr ⟨a,b⟩⟩

theorem Supports.botK : Supports s (⊥ : Cut S) := .of_fixed (by simp)
theorem Supports.unitK : Supports s (Cut.unit : Cut S) := .of_fixed (by simp)

theorem Supported.botK (h : Supported z) : Apart z (⊥ : Cut S) := h.apart .botK
theorem Supported.unitK (h : Supported z) : Apart z (Cut.unit : Cut S) := h.apart .unitK

variable {a b : Mat} {e : Frame a} {f : Frame b}

theorem Supports.graphK (he : Supports s e) (hf : Supports s f) (u : Mor a b) :
    Supports s (Cut.graph e f u : Cut S) :=
  fun g hg => by rw [Cut.smul_graph, he g hg, hf g hg]

theorem Apart.graphK (he : Apart z e) (hf : Apart z f) (u : Mor a b) :
    Apart z (Cut.graph e f u : Cut S) :=
  two he hf fun a b => a.graphK b _

theorem Frame.supports_single {k} (h : k ∈ Key.zone s) : Supports s (Frame.single k) :=
  supports (by simpa)

theorem Frame.supports_keys {v : Finset Key} (h : ↑v ⊆ Key.zone s) : Supports s (Frame.keys v) :=
  supports (by simpa)

theorem Cut.supports_axis {v : Finset Key} (h : ↑v ⊆ Key.zone s) :
    Supports s (axis v : Cut S) := by
  intro g hg
  rw [Cut.smul_axis]
  congr 1
  ext k
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    change Key.rename g k ∈ v
    rwa [Key.zone_rename hg (h hk)]
  · exact fun hk => ⟨_,hk,Key.zone_rename hg (h hk)⟩

theorem Cut.supports_axTo {k} (h : k ∈ Key.zone s) : Supports s (axTo k : Cut S) :=
  fun g hg => by rw [Cut.smul_axTo, Key.zone_rename hg h]

theorem Cut.supports_axFrom {v : Finset Key} (h : ↑v ⊆ Key.zone s) (k : Key) :
    Supports s (axFrom v k : Cut S) :=
  (Frame.supports_keys h).graphK (.of_fixed (by simp)) _

theorem Supports.putK (hx : Supports s X) {k} (h : k ∈ Key.zone s) :
    Supports s (Cut.put k X) := (Cut.supports_axTo h).imageK hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
