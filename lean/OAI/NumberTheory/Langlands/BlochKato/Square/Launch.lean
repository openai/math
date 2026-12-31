module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Portal
public import OAI.NumberTheory.Langlands.BlochKato.Square.Console
public import OAI.NumberTheory.Langlands.BlochKato.Square.StationSweep
import OAI.NumberTheory.Langlands.BlochKato.Cofinal
import OAI.NumberTheory.Langlands.BlochKato.Square.Harvest
import OAI.NumberTheory.Langlands.BlochKato.Square.PairSweepCount
import OAI.NumberTheory.Langlands.BlochKato.Square.BandCount
import OAI.NumberTheory.Langlands.BlochKato.Square.Price

/-!
# Launching a station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Mark

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {K K' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}
variable {B : Surface G}
variable {p : Nat.Primes} {T : Source A B}
variable {α : Actuator S} {L : Grove T.orchard} {F : Fam B.D}

structure Switchboard (α : Actuator S) (L : Grove T.orchard) (F : Fam B.D) [Scene F] where
  Z : Station L F
  nominal : Z.Nominal
  f : Circuit →* F.Aut
  clicks : Clicks Z α f

theorem Ready.launch (hu : HasHulls) (hs : HasSymLifts) (h : Ready α L) :
    ∃ F, ∃ _ : Scene F, Nonempty (Switchboard α L F) := by
  obtain ⟨I,⟨j⟩⟩ := L.harvest
  obtain ⟨F,⟨k⟩⟩ := hu I
  let z : Station L F := ⟨I,j,k⟩
  obtain ⟨_,hz⟩ := z.nominal_lift hs
    ⟨T.book.action.smul_gap,T.book.action.smul_shift,
      fun g _ => shadow_fixed _ g,fun g _ => h.nom g⟩
  let := tapAction (A:=A) α
  obtain ⟨f,t⟩ := z.lifts (Γ:=Circuit) hs
    ⟨fun c => (click α c).turn_gap,fun c m => (click α c).turn_shear (T.book.ok m),
      fun c _ => (click α c).turn_shadow _,fun c _ => h.tapped c⟩
  exact ⟨F,_,⟨⟨z,hz,f,t⟩⟩⟩

namespace Switchboard

variable [Scene F] (k : Switchboard α L F)
include k

theorem valid : F.Valid :=
  k.Z.hull.valid (Harvest.valid k.Z.harvest)

theorem loc : F.Localized :=
  (k.Z.focused k.nominal Fronds.supported).localized_surface

theorem swept : F.Swept :=
  k.Z.swept k.nominal (T.orchard.count_of_sweeps
    (fun _ _ => T.book.action.sweeps T.book.count))

abbrev gates (a : α.Exact) : Gates F where
  gate := k.f
  conj g c d u x := by
    have e : g • c = d := Circuit.ext fun q => by rw [Circuit.smul_apply,u,smul_inv_smul]
    apply Station.ext_family (S:=k.Z)
    intro m
    rw [← smul_cut, ← FamSym.cut, ← FamSym.cut, ← smul_cut,k.nominal,k.clicks,
      k.clicks,k.nominal,smul_tap,e]
  rename t l m g hg c h x := by
    apply Station.ext_family (S:=k.Z)
    intro p
    rw [← smul_cut, ← FamSym.cut,k.nominal,k.clicks]
    exact tap_rename _ _ a l m g hg h _
  local_gate l _ i c u := by
    apply Station.ext_family (S:=k.Z)
    intro p
    rw [← FamSym.cut,k.clicks]
    exact tap_local _ _ l (k.Z.supports k.nominal (i.imp fun g h => by rw [smul_cut,h])) u


theorem console (a : α.Exact) (h : Ready α L) :
    letI := k.gates a
    Console α k.Z :=
  letI := k.gates a; ⟨k.nominal,k.clicks,h.wash_mem⟩

theorem rel_size (i : Inside P) {f : Age G} (hf : 0 ≤ f) :
    (F.ell P.w (F.scalar (B.rel f)) ⊥).toReal =
      vol P.w - (P.box A).size (P.triAge A f) := by
  have hr := B.rel_nonneg.mpr hf
  rw [k.Z.length _ (F.scalar_anti hr),ENNReal.toReal_ofReal (rk_nonneg _), k.Z.view_scalar hr]
  change rk (shadow (T.mark _) _) = _
  rw [← ev_rank _ i,Cut.gap_of_ge (ev_has ..).2,ev_shadow,T.mark_rel,Post.compound_rel, ← P.rk_box (A:=A) bs]
  simp [Ivl.rk,Ivl.size]

theorem scalar : ScalarExact B F.scalar F.ell where
  lower w {f} hf := by
    obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    apply le_trans _ ENNReal.ofReal_toReal_le
    rw [k.rel_size i hf]
    apply ENNReal.ofReal_le_ofReal
    linarith [T.pay.geometry.triAge_upper P hf]
  sharp {f} hf hc := by
    refine (T.pay.price_sharp hf hc).congr (fun t => ?_)
    obtain ⟨P,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) (fun _ => t)
    rw [← e,k.rel_size i hf,T.pay.geometry.triAge_compact P hc,P.tri_size bs,e]

end Switchboard
end OAI.NumberTheory.Langlands.BlochKato.Square
