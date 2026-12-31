module

public import OAI.NumberTheory.Langlands.Base.RelayPaths
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Sectors along a passage

For a component sample representing a given evaluation, each finite
sector of that evaluation is attained eventually along the sample. The
test is positivity of evaluated length on one window of a designated
place. Under finite-level consistency of chosen local embeddings this
also transports finite matching tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Filter Topology

variable {I : Type}

namespace PlaceTower

/-- At level `n` of `T`, the chosen embeddings are also used, upon restriction,
at some higher level of `S`. By internal tower compatibility they will then
agree at all still higher levels in `S`. -/
def Like (S T : PlaceTower) (n : ℕ) (p : Nat.Primes) : Prop :=
  ∃ m, ∃ h : T.K n ≤ S.K m, ∀ (v : AbovePrime (T.K n) p) (w : AbovePrime (S.K m) p),
    w.val.restrict (GField.incl h) = v.val →
    ∀ x, S.cast (S.K m) w (GField.incl h x) = T.cast (T.K n) v x

/-- Eventual agreement at each fixed level and prime (up to reindexing). -/
def Agree (U : UFrame I) (S : I → PlaceTower) (T : PlaceTower) : Prop :=
  ∀ n p, ∀ᶠ i in U.f, (S i).Like T n p

theorem Like.refl (T : PlaceTower) (n p) : T.Like T n p :=
  ⟨n, le_rfl, fun _ _ => T.compat le_rfl⟩

theorem Agree.refl (U : UFrame I) (T : PlaceTower) : Agree U (fun _ => T) T :=
  fun n p => Eventually.of_forall fun _ => .refl T n p

theorem like_of_level {S T : PlaceTower} {n p}
    (hm : T.K n ∈ Set.range S.K)
    (hc : ∀ v : AbovePrime (T.K n) p, S.cast (T.K n) v = T.cast (T.K n) v) :
    S.Like T n p := by
  obtain ⟨m, eqm⟩ := hm
  refine ⟨m, ?_⟩
  refine ⟨eqm.ge, fun v w h x => ?_⟩
  rw [← hc]
  suffices ∀ (E : GField) (e : S.K m = E) (v : AbovePrime E p),
      w.val.restrict (GField.incl e.ge) = v.val →
      ∀ y, S.cast _ w (GField.incl e.ge y) = S.cast E v y
    from this _ eqm v h x
  rintro _ rfl u h'
  exact S.compat le_rfl h'

theorem agree_of_levels {U : UFrame I} {S : I → PlaceTower} {T : PlaceTower}
    (h : ∀ n p, ∀ᶠ i in U.f, (T.K n ∈ Set.range (S i).K) ∧
      ∀ v : AbovePrime (T.K n) p, (S i).cast (T.K n) v = T.cast (T.K n) v) :
    Agree U S T :=
  fun n p => (h n p).mono fun _ hi => like_of_level hi.1 hi.2

end PlaceTower

open scoped Ac
variable {U : UFrame I}

namespace ArithmeticIntersections.Arith.PlaceBridge.Sample

variable {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} {br : PlaceBridge p v w} {e : w.Eval}
  (s : br.Sample e)

/-- Sample axiom also applies to objects transported in a good model,
if they embed into windows. -/
private theorem len_embedded {A : ∀ i, (R i).Bundle} {B : S.Bundle}
    (q : Bridge p A B) (a b : ℝ) {X : ∀ i, (R i).C} {Y : S.C} {m : GoodModel p}
    (g : GoodBridge m X Y) (hg : g.Tor)
    (f : ∀ i, Mor (X i) ((v i).reduce a b (A i).obj)) (hf : ∀ i, (f i).Monic) :
    Tendsto (fun j => j.2.len (X j.1)) s.V.f (𝓝 (e.len Y)) := by
  have hf' := g.mor_monic (br.reduceFrame m q a b) (Eventually.of_forall hf)
  have h := s.len q a b (fun i => (f i).range)
  rw [br.win_eq m, hg.sub_range (br.reduce_tor m q a b),
    e.len_range_aux ((w.isLocal_reduce ..).of_monic hf') hf'] at h
  exact h.congr (fun j =>
    j.2.len_range_aux (((v j.1).isLocal_reduce ..).of_monic (hf j.1)) (hf j.1))


variable [HaveGroupingKit] [GoodModelAPI]
  {r : ∀ i, (R i).Place} {z : S.Place}

theorem len_sector_window (bs : PlaceBridge p r z)
    (h : ∀ i, (r i).SectorOf (v i)) (a b : ℝ) :
    Tendsto (fun j => j.2.len ((r j.1).window a b)) s.V.f (𝓝 (e.len (z.window a b))) := by
  obtain ⟨m⟩ := GoodModelAPI.model p
  refine s.len_embedded p.unit a b (bs.windowFrame m a b)
    (Eventually.of_forall fun i => by infer_instance)
    (fun i => (v i).sectorIn (r i) a b ≫ₐ (tLUnit ((v i).window a b)).inv) ?_
  intro i
  refine Mor.Monic.seq ?_ (tLUnit _).symm.hom_monic
  exact Function.LeftInverse.injective (g := (v i).sectorProj (r i) a b)
    (fun x => by rw [← Mor.seq_apply, (h i).api.in_proj]; simp)

theorem picks (bs : PlaceBridge p r z)
    (h : ∀ i, (r i).SectorOf (v i)) (hp : e.Picks z) :
    ∀ᶠ j in s.V.f, j.2.Picks (r j.1) :=
  (s.len_sector_window bs h 0 1).eventually (lt_mem_nhds hp)

end ArithmeticIntersections.Arith.PlaceBridge.Sample

variable [HaveGroupingKit] [GoodModelAPI]
  {A : I → Base} {B : Base} [∀ i, (A i).Regular] [B.Regular]

namespace ArithmeticIntersections.Arith.PlaceBridge.Sample

variable {r : Base.Relay U A B}

theorem sector {p : Nat.Primes} {e} (s : (r.prime p).Sample e) (F : LField) :
    ∀ᶠ j in s.V.f, (A j.1).sector p j.2 F = B.sector p e F :=
  (s.picks (r.place _ _) (fun i => (A i).subsector_prime (B.p_sector ..))
    (B.picks_sector p e F)).mono fun _ h => (Base.sector_eq_iff _).mpr h

/-- Also for archimedean places. -/
theorem ratSector {v : Langlands.Place ℚ} {e : (B.rat v).Eval}
    (s : (r.place ⊥ (botPlace v)).Sample e) (F : LField) :
    ∀ᶠ j in s.V.f, (A j.1).ratSector v j.2 F = B.ratSector v e F :=
  (s.picks (r.place _ _) (fun i => (A i).subsector_rat (B.restrict_ratSector_rat ..))
    (B.picks_ratSector v e F)).mono fun _ h => (Base.ratSector_eq_iff _).mpr h

end ArithmeticIntersections.Arith.PlaceBridge.Sample

namespace Base

theorem Relay.paths (r : Relay U A B) {T : I → PlaceTower} {T' : PlaceTower}
    (h : PlaceTower.Agree U T T') : r.Paths T T' := by
  rintro p F e _ ⟨n,hn,v,hv,rfl⟩ s
  filter_upwards [s.sector (T'.K n), s.proj.eventually (h n p)] with j hj like
  obtain ⟨m,hm,cmp⟩ := like
  let w : AbovePrime ((T j.1).K m) p := ⟨_,(A j.1).p_sector p j.2 _⟩
  have hw : w.val.restrict (GField.incl hm) = v.val :=
    ((A j.1).restrict_sector p j.2 (GField.toLField_le.mpr hm)).trans
      (hj.trans (B.sector_eq_iff.mpr hv))
  refine ⟨m,hn.trans hm,w,(A j.1).picks_sector .., RingHom.ext fun x => ?_⟩
  have eqn : GField.incl (hn.trans hm) x = GField.incl hm (GField.incl hn x) :=
    ((T j.1).K m).emb.injective (by simp)
  apply congrArg (algebraMap (QpBar p) (Cp p))
  change T'.cast _ v (GField.incl hn x) = (T j.1).cast _ w (GField.incl (hn.trans hm) x)
  rw [eqn, cmp v w hw]

theorem Relay.const_paths (r : Relay U A B) (T : PlaceTower) : r.Paths (fun _ => T) T :=
  r.paths (.refl U T)

theorem ConstPathsAPI.of_deps : ConstPathsAPI :=
  ⟨fun r T => r.const_paths T⟩

end Base

end OAI.NumberTheory.Langlands
