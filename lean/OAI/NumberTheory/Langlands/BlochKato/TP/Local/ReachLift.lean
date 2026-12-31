module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.BelfryFixed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Overcast

/-!
# Lift Reach for air chimes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


namespace Local
open Studio.Fabric Filter

section
variable {F}
variable {n : Pin →+o D} {G : Globe}
variable {A : Act G F n} {cl : Clear F n} {S : Stalks p}
variable {l : Lit p F (timer p n)}
variable (k : Focus F n (⊤ : Spot p) K)

theorem Act.OnAir.cycles_tends (h : A.OnAir cl S l) (z x) :
    E.Rides (Stalks.filter p) (fun i => A.octave cl k d (S.script z i) x)
      (((l.act (k.allSeen d) z).cycles 0) x) := by
  refine Point.Rides.of_le (h.tends k z x.val).tendsto (fun i => ?_)
  exact le_of_eq (E.wager_inj (sheet F K d).subtype Subtype.val_injective _).symm

variable {ι : Type} [DecidableEq ι] {u : ι → D}
variable (r : Riser F K u d)

namespace Riser

def tap (j) : sheet F K (u j) →ₗ[E.R] F.slot K d := r.f.comp (LinearMap.single E.R (fun i => sheet F K (u i)) j)

omit [IsOrderedAddMonoid D] in
theorem total [Fintype ι] (x : ∀ i, sheet F K (u i)) : ∑ j, r.tap j (x j) = r.f x := by
  unfold tap
  simp only [LinearMap.comp_apply,← map_sum,LinearMap.single_apply,Finset.univ_sum_single]

theorem Relay.comm (a : r.Relay A cl k) (h : A.OnAir cl S l) (s : E.Firm (F.slot K d))
    (j z v) :
    r.tap j (((l.act (k.allSeen (u j)) z).cycles 0) v) =
      (l.act (k.allSeen d) z).f (r.tap j v) := by
  refine s.align ((h.cycles_tends k z v).map (r.tap j)) (h.tends k z _) fun i => ?_
  simp only [tap,LinearMap.comp_apply]
  refine Eq.trans ?_ (a.radio (S.script z i) _)
  refine congrArg r.f (funext fun m => ?_)
  by_cases e : m = j
  · subst m
    simp only [LinearMap.single_apply,Pi.single_eq_same]
    rfl
  · simp only [LinearMap.single_apply,Pi.single_eq_of_ne e,map_zero]

end Riser
end

end Local
end OAI.NumberTheory.Langlands.BlochKato.TP


namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir
open Studio DC Function Filter Studio.Lens Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (h : S.Primed)

include h

theorem regular_late (N) {L} (fin : Set.Finite L) (reg : (S.F N).Reg L) (d) :
    ∀ᶠ a in (baseScore K).late,
      S.bed.Wide (d+a) ∧ Ripple.Hits (S.F N) L (d+a) := by
  have wide : ∀ d, ∀ᶠ a in (baseScore K).late, S.bed.Wide (d+a) :=
    (S.P.baseScore_loud _).late_wide (h.loom N).ok
  have w : ∀ᶠ a in (baseScore K).late, ∀ b ∈ corners L d, S.bed.Wide (b+a) :=
    (eventually_all_finite (corners_finite fin d)).mpr fun b _ => wide b
  filter_upwards [wide d, w] with a ha hb
  have van : ∀ e ∈ corners L (d+a), ((S.F N).w e).cx.AtMost 0 := by
    intro e he
    have he' := corners_add he (-a)
    rw [add_neg_cancel_right] at he'
    have we := hb _ he'
    rw [neg_add_cancel_right] at we
    simpa using ((h.loom N).upper ∅ (we.subset (Set.subset_univ _)))
  refine ⟨ha,fun x => ?_⟩
  obtain ⟨y,e⟩ := reg.castH_surj fin van (((S.F N).slot _ _).mkH 0 x)
  exact ⟨(S.F N).Wcycles _ y, ((h.loom N).pos.slot _ _).inj e⟩

variable {G : ℕ → Globe} {C : Carillon S.spools (tack K) G}

theorem reachable (input : ∀ N, EchoInput C N)
    {st : ∀ p [Fact p.Prime], Stalks p} (L : Chimes C) (air : L.OnAir st) :
    L.Reachable S.bed.Wide := by
  classical
  intro p _ N hm J fin reg d x
  obtain ⟨M,_,_,P,f,hf,sync⟩ := input N
  have firm : S.E.Firm ((S.F N).slot J d) :=
    Ripple.firm hf (Eventually.of_forall fun _ => (sheet_solid h N fin reg _).stone.firm)
  obtain ⟨n,q,y,v⟩ := Ripple.echo_high
    (Q:=fun c => S.bed.Wide c ∧ Ripple.Hits (S.F N) J c)
    hf (regular_late h N fin reg d) x
  obtain ⟨r,e⟩ := Ripple.riser hf (fun j => (q j).2)
  let : Fintype (Dot n) := Fintype.ofFinite _
  refine ⟨Dot n,inferInstance,_,r.tap,y,(fun j => (q j).1),
    (r.total y).trans ((e y).eq hf v (fun _ => rfl)),?_⟩
  intro j i k _ _ z x
  have k : Focus (S.F N) (tack K i) (⊤ : Spot p) J := k
  have a : r.Relay (C.act i N) (C.clear i N) k := by
    intro b m u
    exact (e u).comp hf (e _) _ ((C.act i N).carries ((G i).pays_op b m))
      (k.arch (C.clear i N) ((G i).charge_nonneg b m)) ((C.act i N).pen_pay _ k b m)
      (sync i _) (fun _ => rfl)
  exact Riser.Relay.comm k r a (air p i N hm) firm j z x
