module

public import OAI.NumberTheory.Langlands.Brook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Matching.Wring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Aviary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltLaw
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Law.Grow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltConsequences
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Split

/-!
# Wringing in the step; portage to the recut gate

A morphism-recovery argument transfers finite wringing to a weighted step.
Length losses disappear. Every object transports to a bounded sequence of unit
slots, monics split stably, and objects of equal length match stably. This gives
a singleton club. Pointed ports come from slot ports in the closure sense (use
graphs before lifting entries). Thus the gate applies to recognize the club;
we read off tilt realization.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law Filter _root_.Topology

namespace SlopeTilt

open Matching

variable {R : Arith} [Ready R] (t : R.SlopeTilt)

@[instance_reducible] def system : WeightedAct t.cat R.N where
  act := t.act
  coherent := t.coherent
  exact_left := t.exact_left
  exact_right := t.exact_right
  l := t.length
  scales := t.length_act

abbrev Q := t.system.P UFrame.omega

variable [Serre.Available.{0}]

abbrev Lake := t.Q.cat
abbrev bank := t.system.bench UFrame.omega
abbrev Ferry := BExt t.bank t.bank

abbrev trip (b : t.Ferry) : AF t.Lake t.Lake := b.toAF

theorem ticket (b : t.Ferry) (X : t.Lake) :
    len t.Lake (t.trip b X) = len t.Lake X := b.len_eq X

abbrev sail := t.system.boost UFrame.omega

open WeightedAct

variable {t} (r : R.Radix)

/-- Unit slot sequence. -/
def Stops (X : t.Lake) :=
  ∃ u : ℕ → R.N, ∃ h : t.Q.ok (fun i => rail t r (u i)),
    Nonempty (IsoA X (t.Q.obj _ h))

def Runs (b : t.Ferry) :=
  ∀ ⦃X⦄, Stops r X → Stops r (t.trip b X)

variable {r}

theorem Stops.iso {X Y : t.Lake} (h : Stops r X) (e : IsoA X Y) : Stops r Y := by
  obtain ⟨u,k,⟨j⟩⟩ := h
  exact ⟨u,k,⟨e.symm.trans j⟩⟩

variable (t r)

theorem sails (b) (hb) : Runs r (t.sail b hb) := by
  rintro X ⟨u,k,⟨j⟩⟩
  let Y := t.trip (t.sail b hb) (t.Q.obj _ k)
  let e (i) : IsoA (Y.rep i) (rail t r (u i ⊗ₒ b i)) := rail_amp ..
  exact ⟨_,t.Q.ok_epic (fun i => (e i).hom) (fun i => (e i).hom_epic) (t.Q.ok_rep Y),
    ⟨((t.trip _).iso j).trans (t.Q.iso Y _ e)⟩⟩

theorem flow (X : t.Lake) :
    Tendsto (fun i => t.length (X.rep i)) UFrame.omega.f (𝓝 (len _ X)) :=
  t.system.limit _ X

theorem rankFlow (X Y : t.Lake) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    Tendsto (fun i => t.length.rk (f i)) UFrame.omega.f (𝓝 ((len _).rk (t.Q.map X Y f))) :=
  (t.system.transfers _).rk X Y f

private def error (n : ℕ) := 1 / ((n:ℝ) + 1)

omit [Serre.Available] in
private theorem positive (n) : 0 < error n := by unfold error; positivity

omit [Serre.Available] in
private theorem melts : Tendsto error UFrame.omega.f (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

private theorem bounded (Y : t.Lake) {x : ℕ → t.cat}
    (h : ∀ i, t.length (x i) ≤ t.length (Y.rep i) + error i) :
    t.Q.ok x :=
  t.system.ok _ _ ((((t.flow Y).add melts).eventually
    (ge_mem_nhds (lt_add_one _))).mono fun i hi => (h i).trans hi)

private theorem tight (X Y : t.Lake) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (hx : ∀ i, t.length (X.rep i) ≤ t.length.rk (f i) + error i)
    (hy : ∀ i, t.length (Y.rep i) ≤ t.length.rk (f i) + error i) :
    (t.Q.map X Y f).IsIso := by
  have h := (t.rankFlow X Y f).add melts
  rw [add_zero] at h
  exact (len_faithful _).isIso_iff.mpr
    ⟨le_antisymm (Length.rk_le_src ..) (le_of_tendsto_of_tendsto' (t.flow _) h hx),
     le_antisymm (Length.rk_le_tgt ..) (le_of_tendsto_of_tendsto' (t.flow _) h hy)⟩

private theorem tight_epi (X Y : t.Lake) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (he : ∀ i, (f i).Epic)
    (hx : ∀ i, t.length (X.rep i) ≤ t.length (Y.rep i) + error i) :
    (t.Q.map X Y f).IsIso :=
  t.tight X Y f (fun i => by rw [t.length.rk_epic (he i)]; exact hx i)
    (fun i => by rw [t.length.rk_epic (he i)]; exact le_add_of_nonneg_right (positive i).le)

theorem stops_of_clasp (X : t.Lake) (v : ℕ → R.N) (h : ∀ i, Clasp t r (v i) (X.rep i)) :
    Stops r X := by
  choose P f g hf hg hxf hxg using h
  let Y := t.Q.obj P (t.bounded X fun i =>
    le_trans (hxf i).le (le_add_of_nonneg_right (positive i).le))
  have k := t.Q.ok_epic g hg (t.Q.ok_rep Y)
  refine ⟨v,k,⟨(t.tight_epi Y X f hf ?_).iso.symm.trans
    (t.tight_epi Y (t.Q.obj _ k) g hg ?_).iso⟩⟩
  · exact fun i => le_trans (hxf i).le (le_add_of_nonneg_right (positive i).le)
  · exact fun i => le_trans ((hxg i).trans (slot_length ..).symm).le
      (le_add_of_nonneg_right (positive i).le)

theorem recover_monic {X Y : t.Lake} {f : Mor X Y} (hf : f.Monic) :
    ∃ (Z : t.Lake) (g : ∀ i, Mor (Z.rep i) (Y.rep i)) (e : IsoA Z X),
      (∀ i, (g i).Monic) ∧ e.hom ≫ₐ f = t.Q.map Z Y g := by
  obtain ⟨u,h⟩ := t.Q.sub_surjective Y f.range
  let Z := t.Q.obj (fun i => (u i).obj)
    (t.Q.ok_monic _ (fun i => (u i).incl_monic) (t.Q.ok_rep Y))
  let g (i) : Mor (Z.rep i) (Y.rep i) := (u i).incl
  have hg (i) : (g i).Monic := (u i).incl_monic
  have hr : (t.Q.map Z Y g).range = f.range :=
    (t.Q.sub_range Z Y g).symm.trans
      ((t.Q.sub_congr Y (fun i => (u i).range_incl)).trans h)
  exact ⟨Z,g,(t.Q.map_monic Z Y (Eventually.of_forall hg)).iso hf hr,hg,Mor.Monic.iso_hom ..⟩

variable [PowerAPI] [TileAPI] [Map.SpecAPI]

theorem bundle_cover (X : t.Lake) :
    ∃ (b : t.Ferry), Runs r b ∧
      ∃ (A : ℕ → R.Bundle) (h : t.Q.ok (fun i => t.cut (A i).obj)),
        Nonempty (IsoA (t.Q.obj _ h) (t.trip b X)) := by
  choose b A f hb h hf using fun i => near_cover t r (X.rep i) (positive i)
  let Y := t.trip (t.sail b hb) X
  have k := t.bounded Y (x := fun i => t.cut (A i).obj)
    (fun i => (h i).trans (add_le_add (t.length.rk_le_tgt _) le_rfl))
  refine ⟨_,t.sails r b hb,A,k,⟨(t.tight (t.Q.obj _ k) Y f h ?_).iso⟩⟩
  intro i
  change t.length (t.act (X.rep i) (b i)) ≤ _
  rw [t.length_act,hb,mul_one]
  exact hf i

private theorem bundle_row (A : ℕ → R.Bundle) (k : t.Q.ok (fun i => t.cut (A i).obj))
    (X : t.Lake) (f : ∀ i, Mor (X.rep i) (t.cut (A i).obj)) (hf : ∀ i, (f i).Monic) :
    ∃ (b : t.Ferry), Runs r b ∧
      ∃ (Z : t.Lake), Stops r Z ∧
        ∃ q : Mor (t.trip b (t.Q.obj _ k)) Z, Mor.IsIso ((t.trip b).map (t.Q.map X (t.Q.obj _ k) f) ≫ₐ q) := by
  let Y := t.Q.obj _ k
  choose b v z q hb hq hz hc using fun i => wring t r (hf i) (positive i)
  let c := t.sail b hb
  let F := t.trip c
  let Z := t.Q.obj z (t.Q.ok_epic _ hq (t.Q.ok_rep (F X)))
  refine ⟨c,t.sails r b hb,Z,t.stops_of_clasp r Z v hc,t.Q.map (F Y) Z q,?_⟩
  have sq : F.map (t.Q.map X Y f) =
      t.Q.map (F X) (F Y) (fun i => (t.act.right (b i)).map (f i)) :=
    t.system.pool_map_raw UFrame.omega (X := X) (Y := Y) f (aid (seqBattery _ b hb))
  change Mor.IsIso (F.map _ ≫ₐ _)
  erw [sq, ← t.Q.map_seq]
  refine t.tight_epi _ _ _ hq fun i => ?_
  change t.length (t.act (X.rep i) (b i)) ≤ _
  rw [t.length_act,hb,mul_one,add_comm]
  exact hz i

theorem dock {X Y : t.Lake} {m : Mor X Y} (hm : m.Monic) :
    ∃ b : t.Ferry, Runs r b ∧ Stops r (t.trip b X) ∧
      ∃ s, (t.trip b).map m ≫ₐ s = aid _ := by
  obtain ⟨b,hb,A,k,⟨e⟩⟩ := t.bundle_cover r Y
  have hi : Mor.Monic ((t.trip b).map m ≫ₐ e.inv) :=
    (show ((t.trip b).map m).Monic from b.exact.map_monic hm).seq e.inv_monic
  obtain ⟨X',g,j,hg,sq⟩ := t.recover_monic hi
  obtain ⟨c,hc,Z,hz,q,hq⟩ := t.bundle_row r A k X' g hg
  let F := t.trip (b.seq c)
  let p := (t.trip c).map e.inv ≫ₐ q
  have h : Mor.IsIso (F.map m ≫ₐ p) := by
    have v := ((t.trip c).map_isIso j.inv_isIso).seq hq
    rw [← sq, ← Mor.seq_assoc, ← AF.map_seq,j.inv_hom_seq,
        AF.map_seq,Mor.seq_assoc] at v
    exact v
  refine ⟨b.seq c,fun _ h => hc (hb h),hz.iso h.iso.symm,p ≫ₐ h.iso.inv,?_⟩
  exact (Mor.seq_assoc (F.map m) ..).symm.trans h.iso.hom_inv

theorem land (X : t.Lake) :
    ∃ b : t.Ferry, Runs r b ∧ Stops r (t.trip b X) := by
  obtain ⟨b,h,k,-⟩ := t.dock r (Mor.IsIso.aid X).monic
  exact ⟨b,h,k⟩

omit [TileAPI] [Map.SpecAPI] in
private theorem match_stops {X Y : t.Lake} (hx : Stops r X) (hy : Stops r Y)
    (h : len _ X = len _ Y) :
    ∃ b : t.Ferry, Nonempty (IsoA (t.trip b X) (t.trip b Y)) := by
  obtain ⟨u,hu,⟨e⟩⟩ := hx
  obtain ⟨v,hv,⟨j⟩⟩ := hy
  let X' := t.Q.obj _ hu
  let Y' := t.Q.obj _ hv
  choose b f hb hf using fun i => rail_match t r (u i) (v i)
  let F := t.trip (t.sail b hb)
  have k : (len _).rk (t.Q.map (F X') (F Y') f) = min (len _ X') (len _ Y') :=
    tendsto_nhds_unique (t.rankFlow (F X') (F Y') f)
      (((t.flow X').min (t.flow Y')).congr (fun i =>
        (congrArg₂ _ (rail_length ..) (rail_length ..)).trans (hf i).symm))
  have h' : len _ X' = len _ Y' :=
    ((len _).iso e).symm.trans (h.trans ((len _).iso j))
  have k' : (t.Q.map (F X') (F Y') f).IsIso := by
    rw [(len_faithful _).isIso_iff,k,t.ticket,t.ticket,h',min_self]
    exact ⟨rfl,rfl⟩
  exact ⟨_,⟨(F.iso e).trans (k'.iso.trans (F.iso j.symm))⟩⟩

include r in
theorem meet (X Y : t.Lake) (h : len _ X = len _ Y) :
    ∃ b : t.Ferry, Nonempty (IsoA (t.trip b X) (t.trip b Y)) := by
  obtain ⟨b,-,hx⟩ := t.land r X
  obtain ⟨c,hc,hy⟩ := t.land r (t.trip b Y)
  obtain ⟨d,j⟩ := t.match_stops r (hc hx) hy (by simpa only [ticket])
  exact ⟨b.seq (c.seq d),j⟩

include r in
theorem club : Club (· = t.bank) where
  split := by
    rintro _ rfl X Y m hm
    obtain ⟨b,-,-,s,h⟩ := t.dock r hm
    exact ⟨_,rfl,b,s,h⟩
  iso := by
    rintro _ rfl X Y h
    obtain ⟨b,j⟩ := t.meet r X Y h
    exact ⟨_,rfl,b,j⟩

end SlopeTilt
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law Filter _root_.Topology

namespace SlopeTilt

open Matching Recut

variable {R : Arith} [Ready R] (t : R.SlopeTilt) (r : R.Radix)
variable {ι : Type} [Fintype ι]

private theorem pinpoint {u v : R.N} {X : t.cat} (x : ι → Mor X (rail t r u))
    {m : Mor X (rail t r v)} (hm : m.Monic) :
    t.system.pv ⟨_,_,x⟩ ∈ air r _ := by
  have := (r.pitch_slot 1 v).isBundle
  obtain ⟨A,_,e,hA,-⟩ := reveal t hm
  choose f hf using fun i => t.cut_full hA (e.hom ≫ₐ x i)
  apply subset_closure
  refine ⟨⟨u,A,f,hA⟩,?_⟩
  beta_reduce
  rw [← t.port]
  exact Reading.vals_iso _ _
    ⟨e, .refl _, fun i => (Mor.seq_aid _).trans (hf i)⟩

private theorem graphed {C D : Ac.{0}} [Abel C] [Abel D] (q : AF C D)
    {X Y : D} (x : ι → Mor X Y)
    (recover : ∀ (B : C) (m : Mor X (q B)), m.Monic →
      ∃ (A : C) (f : Mor A B) (d : IsoA (q A) X), f.Monic ∧ d.hom ≫ₐ m = q.map f)
    {o : ι} (ho : (x o).Monic) {S : C} (j : IsoA Y (q S)) :
    ∃ (A : C) (g : ι → Mor A S) (f : Mor A (bipro (fun _ : ι => S))),
      Nonempty (((Fmt.mk _ _ g).map q).Iso ⟨_,_,x⟩) ∧ f.Monic := by
  let m := bipro.lift (fun i => x i ≫ₐ j.hom) ≫ₐ (q.biproIso (fun _ : ι => S)).inv
  have proj (i) : m ≫ₐ q.map (bipro.proj _ i) = x i ≫ₐ j.hom := by simp [m]
  have hm : m.Monic := .of_seq ((proj o).symm ▸ ho.seq j.hom_monic)
  obtain ⟨A,f,d,hf,hd⟩ := recover _ m hm
  refine ⟨_,(fun i => f ≫ₐ bipro.proj _ i), f, ⟨⟨d,j.symm,fun i => ?_⟩⟩, hf⟩
  change q.map (f ≫ₐ _) ≫ₐ j.inv = d.hom ≫ₐ x i
  rw [AF.map_seq,← hd,Mor.seq_assoc d.hom m,proj]
  simp

variable [Serre.Available.{0}]

abbrev pv (p : Fmt t.Lake ι) := p.portVal t.bank.S.toBiAF

private theorem recov {X : t.Lake} (B : t.Q.Seq) (m : Mor X (t.Q.q B)) (hm : m.Monic) :
      ∃ (A : t.Q.Seq) (f : Mor A B) (d : IsoA (t.Q.q A) X),
        f.Monic ∧ d.hom ≫ₐ m = t.Q.q.map f := by
    obtain ⟨Z,g,d,hg,hd⟩ := t.recover_monic hm
    exact ⟨_, t.Q.raw Z (t.Q.q B) g, d, (t.Q.seq_monic_iff _).mpr hg, hd⟩

private theorem enter {X Y : t.Lake} (x : ι → Mor X Y) (hy : Stops r Y)
    {o : ι} (ho : (x o).Monic) :
    t.pv ⟨_,_,x⟩ ∈ air r _ := by
  obtain ⟨u,k,⟨j⟩⟩ := hy
  let S := t.Q.seqObj _ k
  obtain ⟨A,g,f,⟨e'⟩,hf⟩ := graphed t.Q.q x (t.recov) ho (S := S) j
  let p := Fmt.mk _ _ g
  have he : t.pv (p.map t.Q.q) = t.pv ⟨_,_,x⟩ :=
    Fmt.portVal_iso e' t.bank.S.toBiAF
  rw [← he]
  apply isClosed_closure.mem_of_tendsto (t.system.step_vals UFrame.omega p)
  refine Eventually.of_forall fun n => ?_
  let e := ((t.Q.eval n).biproIso (fun _ : ι => S)).trans
    ((rail t r).biproIso (fun _ : ι => u n)).symm
  exact pinpoint t r (u := u n) (X := t.Q.eval n A)
    ((p.map (t.Q.eval n)).arr) (((t.Q.seq_monic_iff f).mp hf n).seq e.hom_monic)

theorem pv_trip (p : Fmt t.Lake ι) (b : t.Ferry) :
    t.pv (p.map (t.trip b)) = t.pv p :=
  (portVal_scales (C := t.Lake) (D := t.Lake) p (S := t.bank.S.toBiAF)
    (T := t.bank.S.toBiAF) b.scales ⟨b.move,b.natural⟩).trans (one_smul _ _)

variable [PowerAPI] [TileAPI] [Map.SpecAPI]

theorem points_air (ι : Type) [Fintype ι] : Ink.points t.bank.S ι ⊆ air r _ := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨X,x,-,rfl⟩
  obtain ⟨b,-,hs⟩ := t.land r X
  change t.pv (Fmt.pointed x) ∈ _
  rw [← t.pv_trip _ b]
  refine t.enter r _ hs (o := none) ?_
  change ((t.trip b).map (aid X)).Monic
  rw [AF.map_aid]
  exact (Mor.IsIso.aid _).monic

end SlopeTilt

variable [PowerAPI] [TileAPI] [Map.SpecAPI] [RichAPI] [DiagonalAPI] [LimitsAPI]
variable [Serre.Available.{0}] [ExRegAPI]
variable [PortCriterion] [InkAPI] [ThawAPI] [Recut.Engine]

theorem tilt_of_air (R : Arith) [Ready R] : R.TiltComparison := by
  obtain ⟨t⟩ := R.nonempty_slopeTilt
  obtain ⟨r⟩ := Rich.radix (R := R)
  have hb := t.bank.realizable (t.club r) (Rich.strong R)
    (Recut.reflects (Rich.splitsAfter R) t.bank r (t.points_air r))
  have hr : RespectsSplit R.tiltRank := by
    have e : @tiltRank R = (fun _ _ f => t.length.rk (t.cut.map f)) := by
      funext X Y f
      exact (t.rk_cut f).symm
    rw [e]
    exact t.length.respectsSplit.map t.cut
  apply tiltComparison_iff.mpr
  refine (PortCriterion.of_endo R.nAction R.tiltRank hr ?_).realizable
  intro X n x
  let p : Fmt R.C (Fin n) := ⟨X,X,x⟩
  rw [tiltRank_monic (Mor.IsIso.aid X).monic]
  change (callPort p).Admissible
  obtain ⟨q,h⟩ := t.system.step_constant UFrame.omega (p.map t.cut)
  exact (h.trans (t.port p)) ▸ (realizable_iff_portVal _).mp hb q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
