module

public import OAI.NumberTheory.BSD.C07.Trial.Assembly
public import OAI.NumberTheory.BSD.C07.Trial.Probability
public import OAI.NumberTheory.BSD.C07.Payload.Length
public import OAI.NumberTheory.BSD.C12.Test.Short
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Contrast
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
import OAI.NumberTheory.BSD.C07.Payload.Law
import OAI.NumberTheory.BSD.C07.Payload.Form
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C07.Melt.Rank.API
import OAI.NumberTheory.BSD.C07.Trial.Gallery
import OAI.NumberTheory.BSD.C07.Melt.Combustion

/-!
# Assembly proof

* Use Gallery of masks, giving Kit for each stain.
* Law consistency and masked form positivity via Mosaic.
* Signed masses on a portrait via ContrastAPI with Kit form.
* Apply Gallery Cert to get calibration.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.Gallery

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open RankCircuits.EC (Geo)
open scoped HeckeWeil.AR.DualLen Quaternion RealInnerProductSpace

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
variable {K : ℝ} {U : Thermos S E ι}

section

variable {R : (d : Dial) → Recipe S E d} (g : Gallery U K R)

def kit (p : Stain) : Kit S E ⊤ ι :=
  ⟨U.pkt, U.marks, (g.mask · p)⟩

lemma validKit [Probability] (p : Stain) : (g.kit p).Valid K where
  pkt := g.valid.pkt
  act := g.valid.marks
  mask A := (g.special p A).toBase
  mask_pkt := g.pkt p
  mask_wall := g.wall p
  mask_act := g.mark p

lemma consistent [Probability] [PacketSys.Shortening] : g.Consistent :=
  fun p _ ha => (g.validKit p).law_diag ha

end

private lemma mask_proj {η : Type} [Finite η] (T : Board S E ι η)
    (M : Masks (T.X.R T.a) ⊤) (F : Set (Z ⊤)) :
    (T.maskProj M F).drange = toDual (M.mask T.B T.w F) ⊗ᵈ ⊤ := by
  rw [Board.maskProj, Hom.drange_tens, Label.proj,
    ← Hom.toDual_ker, Cell.ker_proj,
    ← Hom.toDual_ker, Hom.ker_id]
  rfl

variable [AmbientAPI] [MosaicAPI] [CoupledCutsAPI]

/-- On a fitted split, the through cut is exactly the masked diagonal:
dually, board diagonal intersect mask drange. -/
private lemma split_through
    {T : Portrait ι} {D : Kit S E ⊤ ι} {d c : ℚ}
    (hd : D.Valid K) (hT : T.Valid) (hf : T.Fit d c)
    (F : Set (Z ⊤)) :
    let C := T.pair D
    let a := T.fill d
    let b := fun _ : Unit => c
    let wt := C.wt a b
    let X := T.through D F
    let W := toDual ((D.mask (.diag a)).mask T.B T.w F)
    X.Good wt ∧
    toDual (((C.splitMap a b).fiber).map (X.eval wt)) =
      W ⊗ᵈ ⊤ ⊓ T.boardDiag D d c := by
  intro C a b wt X W
  have hp : T.studio.Picture D a b (T.diag D) (T.boardDiag D d c) := by
    change T.studio.PictureAt D a b wt _ _
    have e : wt = Portrait.wt d c := T.pair_wt_fill D d c
    rw [e]
    exact hT.picture hd hf
  refine ⟨hp.good_through F, (congrArg toDual (hp.map_through F)).trans ?_⟩
  refine ((hp.stable F).dmap_eq_inf (Board.maskProj_sq ..)).trans ?_
  rw [inf_comm]
  exact congrArg (· ⊓ T.boardDiag D d c)
    (mask_proj (T.board D d c) (D.mask (.diag a)) F)

variable [Probability] [ContrastAPI]

section

variable {P : Probes E S.A.N}
variable (g : Gallery U K (recipe S E P none))

def form (T : Portrait ι) (p : Stain) (F : Set (Z ⊤)) : QPair :=
  T.form (g.kit p) P F 0

variable (hP : P.Good S.k.N)
include hP

/-- Temporary trial hits on the phase mask read the mixed entry, via
the through cut at two widths: at dial half-widths for room, at dial widths
to identify the cut. -/
lemma mix {T : Portrait ι} (hT : T.Valid) {d : Dial} (he : d.ell = T.l)
    (hd : d.Good T.B T.e)
    (p : Stain) (F : Set (Z ⊤)) (q : Fin 4) :
    let a := T.fill d.aq
    let W := toDual ((g.mask (.diag a) p).mask T.B T.w F)
    ∑ σ, sign σ * len
        (W ⊗ᵈ ⊤ ⊓ (recipe S E P none d).hit U T.i T.τ a T.B T.w (some T.e) (q,σ)) =
      4 * (δ : ℝ)^2 * d.r * d.s * ⟪qb q, (g.form T p F).entry (vAxis .E) (hAxis .E)⟫ := by
  intro a W
  have ha := hT.fill_pos d.aq_pos
  have hi := T.fill_i d.aq
  have hf : T.Fit (d.aq/2) (d.cq/2) := ⟨half_pos d.aq_pos, half_pos d.cq_pos, hd.half_harm⟩
  have hf' : T.Fit d.aq d.cq := hf.mono
    (half_le_self d.aq_pos.le) (half_le_self d.cq_pos.le)
  refine ContrastAPI.cal (tag := none) (a₀ := T.a) (d := d) (W := W) (τ := T.τ) (e := T.e)
    hP g.valid ha hi (fun _ h => T.fill_of_ne _ h) (T.fill_i _) q
    (T.through (g.kit p) F) (split_through (g.validKit p) hT hf F).1 ?_
  rw [he]
  exact congrArg ofDual (split_through (g.validKit p) hT hf' F).2

variable [BoardAPI] [PacketSys.Shortening] [Probes.API] [Probes.ShortAPI] [LengthAPI] [EP.EulerAPI]

/-- Calibration certificate. To exploit positivity and length formulas
we use the form at a fitted width; the mixed entry is unaffected. -/
lemma cert (T : Portrait ι) (hT : T.Valid) :
    Cert g.law T (g.form T) := by
  obtain ⟨d, he, hd⟩ := dial hT
  obtain ⟨b,hf⟩ := T.exists_fit
  let H p F := T.form (g.kit p) P F (Portrait.wt b b)
  have same p F : (H p F).entry (vAxis .E) (hAxis .E) =
      (g.form T p F).entry (vAxis .E) (hAxis .E) :=
    hT.mix_wt (g.validKit p) hP F b b
  suffices cert' : Cert g.law T H from ⟨cert'.seals, fun hs _ hF =>
    (same _ _).symm.trans (cert'.calibrated hs hF)⟩
  refine g.consistent.cert hT he hd (recipe_valid hP ..).rank_fuel ?_ ?_ ?_ ?_
  · intro p F _ q
    exact hT.form_pos (g.validKit p) hP F hf _
  · intro p F hF
    exact hT.form_yy (g.validKit p) hP hF hf
  · intro p F hF
    exact hT.form_zz (g.validKit p) hP hF hf
  · intro p F _ q a W
    rw [same]
    exact g.mix hP hT he hd p F q

variable [Nonempty ι]

lemma seals : ∀ B, Sealed g.law B := Sealed.of_cert (g.cert hP)

lemma calibrated : (g.kit .finish).Calibrated P (fun x => x) where
  meas := measurable_subtype_coe
  mix T hT _ hF := (g.cert hP T hT).calibrated (g.seals hP T.B) hF

end

variable [BoardAPI] [PacketSys.Shortening] [Probes.API] [Probes.ShortAPI] [LengthAPI] [EP.EulerAPI]

public theorem assembly : Assembly where
  assemble h _ hp inp := by
    obtain ⟨g⟩ := exists_gallery h inp
    exact ⟨_, g.validKit .finish, g.calibrated hp,
      fun ha => ⟨g.special .finish _, (g.exhibit ha).crossComm .finish,
        g.consistent.feeds (g.seals hp) ha⟩⟩

end OAI.NumberTheory.BSD.C07.Trial.Gallery
