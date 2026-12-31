module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Seats
import OAI.NumberTheory.Langlands.LatticeModifications.Camp.Chair

/-!
# URI graduation at seated epochs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Notary
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape} {I : Type} {W : I → WireSys B.N}

variable (z : Origin l a) (x : ℕ)

open Terrain Tender Supply

variable (r s : Mission.Run W o l (fun _ => a))
variable (U : UFrame I) (G : Face) (t t' : Terrain l (fun _ => a))

variable {z x r s U G t t'} {D : Daylight S} {b : Col} {A : Badges}
variable {g : I → Badge → ℕ} {f : Pose l}

section

variable {J : Type} {u v : l.Rigging J I}

omit [VelocityKit] in
private lemma Dawn.glow (h : z.Dawn x r U G t D b A g)
    (p : (z.camp r t u).Fair U G) (hf : z.Valid f) :
    (z.claim f x r t).Glow D U g A where
  works := p.works
  year := h.flight
  dawn := ⟨z.j, h.morn _ (hf.first_light h.locked) rfl, hf.fare⟩
  fits := p.fits.mono ((Finset.subset_insert _ _).trans h.shaft)

private lemma Seats.shares (hs : z.Seats r s U G t t')
    (shaft : insert b A.face ⊆ G)
    (p : (z.camp r t u).Fair U G)
    (q : (z.camp s t' v).Fair U G) :
    (z.claim f x r t).Shares U A b (z.claim f x s t') := by
  intro C zoom slots _ on
  have h : On U G C zoom := ⟨on.face.trans shaft,on.flight⟩
  obtain ⟨y,a,b⟩ := hs.common C zoom ⟨h,by simp [slots]⟩
  exact ⟨y,(p.pass_iff h _).mp a,(q.pass_iff h _).mp b⟩

private lemma Dawn.vibrates (h : z.Dawn x r U G t D b A g)
    (p : (z.camp r t u).Fair U G)
    {H : Face} (inc : G ⊆ H)
    {c : Tuner} {φ : ∀ i, Broadcast S B (W i) H c}
    (k : (z.camp r t u).Seated U f.A (fun _ => f.seat) φ) :
    (z.claim f x r t).Vibrates U A b H φ := by
  refine k.vibrates (F₁ := z.fleck f x _) (u := f.price) (h.shaft.trans inc)
    h.slot (by exact h.hub) (p.climate.mono h.shaft) (fun _ => 1) tendsto_const_nhds
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => ?_)
  change f.seat.label = (z.blot f).addr 1
  simp only [Blot.addr, map_one, inv_one, one_smul]

end

variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}
variable [Serre.Available.{0}]
variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]

private lemma Seats.peer (hs : z.Seats r s U G t t')
    (a₁ : z.Dawn x r U G t D b A g)
    (a₂ : z.Dawn x s U G t' D b A g)
    (hf : z.Valid f)
    (theatre : Playhouse S B good)
    (treaty : Treaty D good)
    (ok : good o l) :
    A.Nonempty ∧ (z.claim f x r t).Peer U g A (z.claim f x s t') := by
  obtain ⟨_,u,v,p,q,ban,M,H,inc,_,L,h,k,e⟩ := hs.office
  refine ⟨(a₁.glow p hf).nonempty, ?_⟩
  let stool : I → Stool l := fun _ => f.seat
  let φ := (z.camp r t u).play M L stool
  have carved : ∀ᶠ i in U.f, (stool i).Carved :=
    Eventually.of_forall fun _ => hf.carved
  have cp : (z.camp r t u).Seated U f.A stool φ :=
    theatre.carved ok h carved _
  have cq : (z.camp s t' v).Seated U f.A stool φ := by
    obtain ⟨d,pd⟩ := theatre.carved ok k carved f.A
    refine ⟨d, ?_⟩
    filter_upwards [pd,e] with i hi ei
    dsimp only [φ,Camp.play]
    rw [ei]
    exact hi
  exact treaty.peer ok ok
    ⟨a₁.glow p hf, a₂.glow q hf, a₁.vibrates p inc cp, a₂.vibrates q inc cq,
      rfl, rfl, hs.shares a₁.shaft p q⟩

lemma degree_of_showings {w : I → Sigils}
    (h : Almanac.Across U fun V => z.Showing x r s V D w)
    (theatre : Playhouse S B good)
    (treaty : Treaty D good)
    (ok : good o l) (hf : z.Valid f) :
    z.Degree f x r s U w := by
  obtain ⟨_,_,_,e,h⟩ := h
  refine graduate ⟨_,_,_,e,h.mono fun _ hV => ?_⟩
  obtain ⟨_,T,T',k,_,C,zoom,d,d',hw⟩ := hV
  obtain ⟨ne,peer⟩ := k.peer d d' hf theatre treaty ok
  exact ⟨C,ne,zoom,hw,T,T',peer⟩

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
