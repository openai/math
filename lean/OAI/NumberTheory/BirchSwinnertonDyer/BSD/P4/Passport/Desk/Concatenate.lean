module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Tickets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Ride
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.API

/-!
# Concatenation

Stamp valid packets and travel as a convoy. Get flying for the root
vector, with exact augmentation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk

open Common Columns P2 Stamp Filter
open scoped Analytic Topology

variable {D : Desk} {p : D.Way} {t : Trial} {P : D.Packet t} {c : ℝ} {B : Pole} {K : ℝ}

lemma ready_lc (P : D.Packet t) (p : D.Way) (c : ℝ) :
    IsLocallyConstant (fun γ (d : Day P) => d.Ready p c γ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
  have hg : ∀ᶠ τ in 𝓝 γ, ∀ (m : ℕ+) (_ : (m : ℕ) ∣ t.N), D.G m τ p = D.G m γ p := by
    have bd := (Set.finite_Iic (t.N : ℕ)).preimage (f:=fun m : ℕ+ => m.val)
      Subtype.val_injective.injOn
    have fin : {m : ℕ+ | (m : ℕ) ∣ t.N}.Finite :=
      bd.subset fun _ h => Nat.le_of_dvd t.N.pos h
    exact (eventually_all_finite fin).mpr fun m _ => (D.H_tip_lc m p).eventually_eq γ
  have hs : ∀ᶠ τ in 𝓝 γ, ∀ e (s : Seal (P.span e) D.height t),
      s.Clear c τ = s.Clear c γ ∧ s.Local τ = s.Local γ := by
    refine eventually_all.mpr fun e => ?_
    filter_upwards [(Seal.clear_lc (P.span e) D.height t c).eventually_eq γ,
      (Seal.local_lc (P.span e) D.height t).eventually_eq γ]
      with τ he hf s using ⟨congrFun he s, congrFun hf s⟩
  filter_upwards [hg,hs] with τ hg hs
  funext d
  rw [Day.Ready, Day.Ready]
  simp +contextual only [(hs ..).1,(hs ..).2,hg]

structure Schedule (p : D.Way) (c : ℝ) (B : Pole) (K : ℝ) (t : Trial) where
  packet : D.Packet t
  valid : packet.Valid p c B K
  day : LocallyConstant ArchSector (Day packet)
  ready (γ) : (day γ).Ready p c γ

lemma schedule (h : P.Valid p c B K) : Nonempty (Schedule p c B K t) := by
  have : Nonempty (Day P) := (h.daily 1).nonempty
  exact ⟨P,h,⟨_,(ready_lc P p c).comp Classical.epsilon⟩, fun _ => Classical.epsilon_spec (h.daily _)⟩

variable {R : Realization} [R.World]

namespace Schedule

variable (A : Anvil R D.height)

abbrev roll (s : Schedule p c B K t) (e) : Roll (s.packet.span e) D.height t :=
  ⟨_,s.day.isLocallyConstant.comp (fun d => d.seal e)⟩

def ride (s : Schedule p c B K t) : Ride R (D.sectorRep p) t where
  L := s.packet.L
  n := s.packet.n
  note e := A.print (s.roll e)
  trail y := (s.day (sector y)).trail

lemma rings (s : Schedule p c B K t) : (s.ride A).Rings (5*c) := by
  intro y a i j
  let e := (s.day (sector y)).trail.edge a
  have h := A.echo (s.roll e) (s.valid.charged e) y ((s.ready _).2.1 a) i j
  rw [Matrix.sub_apply,Matrix.one_apply] at h
  exact h

lemma carries (s : Schedule p c B K t) :
    (s.ride A).Carries D.height (5*c) ((5:ℝ) • B) := by
  intro ℓ n hd
  have h := PNat.dvd_iff.mp hd
  refine ⟨fun e => A.ink (s.packet.manual e) _ h, fun _ => A.ink_unitri _ _ _,
    fun e => A.ink_paid (s.packet.manual e) (s.valid.charged e) _ h, fun z => ?_⟩
  obtain ⟨H,start,finish,hi⟩ := (s.ready (sector z)).2.2 _ h
  exact ⟨H,start,finish,fun e => A.files (s.roll e) z _ _ _ _ _ (hi e)⟩

lemma convoy (hc : 1 ≤ c) (s : ∀ t, Schedule p c B K t) :
    Convoy D.height (fun t => (s t).ride A) (5*c) ((5:ℝ) • B) := by
  refine ⟨fun t e => A.print_unitri ((s t).roll e),
    fun t => (s t).rings A,
    fun t => (s t).carries A, ?_, Few.of_exp fun t => (s t).valid.length⟩
  classical
  let Edges (t) : Log.Shape :=
    letI := Fintype.ofFinite (s t).packet.L.Edge
    .of (s t).packet.L.Edge
  have few : Few (fun t => Fintype.card (Edges t)) := by
    refine Few.of_exp (c := K) fun t => ?_
    rw [← Nat.card_eq_fintype_card]
    exact (s t).valid.palette
  let ids (t) := Edges t * (Log.Shape.of (D.ι × D.ι))
  refine (Light.of_list ids (fun t i => A.print ((s t).roll i.1) i.2.1 i.2.2)
    (few.prodShape (.const _)) ?_ ?_).subset ?_
  · exact fun t i => A.print_paid _ ((s t).valid.charged i.1) _ _
  · intro I b t hb j
    exact A.print_trade (fun i => (s (t i)).roll (j i).1) hc hb
      (fun i => (s (t i)).valid.charged _) (fun i γ => ((s (t i)).ready γ).1 _)
      (fun i => (j i).2.1) (fun i => (j i).2.2)
  · rintro t _ ⟨e,i,j,rfl⟩
    exact ⟨⟨e,i,j⟩,rfl⟩

end Schedule

public theorem Tickets.fare (h : D.Tickets p) (R : Realization) [R.World] :
    Fly R (D.sectorRep p) (Pi.single D.height.base 1)
      (Set.range (Pi.single D.height.base)) := by
  obtain ⟨c,hc,B,hB,K,h⟩ := h
  have schedules (t) : Nonempty (Schedule p c B K t) := (h t).elim fun _ => schedule
  obtain ⟨A⟩ := nonempty_anvil R D.height
  exact (Schedule.convoy A hc (fun t => (schedules t).some)).fly (by positivity)
    (smul_nonneg (by norm_num) hB)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
