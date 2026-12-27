module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Tap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Layer

/-!
# Calendar and periodicity

Calendars of auxiliary layers, and the two-periodic coefficient
resolution for clearing real-place cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open Replay Cascade Layers BSDSpec.Laurent.Layers BSD.Common BSD.SharedCat

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K}

abbrev Almanac (S : Finset Nat.Primes) (r : Ref K) :=
  Tableau S (fun v : SPlace K S => GalS.loc S r v.val)

variable (t : Almanac S r)

abbrev Works (d : ℤ) (M : EFin K S ℤ) (n : Level (GalS K S)) :=
  BSDSpec.Laurent.Layers.Adequate t (eRack S r) d M n

lemma sub_of_zero {M : EFin K S ℤ} (h : IsZero M) : Subsingleton M.obj := by
  have hx (x : M.obj) : x = 0 := congrArg (fun f => f.hom x) (h.eq_of_src (𝟙 M) 0)
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

lemma works_zero (s : t.Supply) (d) (M : EFin K S ℤ) (h : IsZero M) (n) : Works t d M n := by
  let l := (eRack S r).globalView
  have hz : Subsingleton (l.obj M).B := sub_of_zero h
  obtain ⟨_, _, _, H, ⟨_, _, _, h4⟩, _⟩ := s.exists_safe (l.obj M) ((eRack S r).home M)
  intro _
  refine ⟨1, H, ⟨fun p hp => (p.property.not_dvd_one hp).elim,
    ⟨fun _ => hz.elim .., fun _ _ _ => hz.elim ..⟩, fun _ _ => Subsingleton.elim .., h4⟩,
    fun _ _ => one_dvd _⟩

variable {J : Type*} [Category.{0} J] {R : Type} [CommRing R]

abbrev Queue (J : Type*) [Category.{0} J] (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) := J ⥤ (Level (GalS K S))ᵒᵖ

def Keeps (d : ℤ) (l : Queue J K S) (x : J ⥤ Bd (EFin K S R)) : Prop :=
  Warm (fun j M => Works t d ((EFin.ab K S R).obj M) (l.obj j).unop) x

lemma keeps_three (l : Queue J K S) (x : J ⥤ Bd (EFin K S R)) : Keeps t 3 l x :=
  fun _ _ h => (by omega : (3:ℤ) ≠ 2) h |>.elim

lemma works_refine (s : t.Supply) {d M n n'}
    (h : Works t d M n) (i : n' ≤ n) : Works t d M n' :=
  fun hd => s.safe_mono (h hd) i

structure Calendar (J : Type*) [Category.{0} J] (S : Finset Nat.Primes) where
  rent : J → Lease S
  mono {i j} (f : i ⟶ j) : rent i ≤ rent j

def paid (s : t.Supply) (c : Calendar J S) : Queue J K S where
  obj j := .op (t.lease (c.rent j))
  map f := (homOfLE (s.anti (c.mono f))).op
  map_id _ := Subsingleton.elim ..
  map_comp _ _ := Subsingleton.elim ..

lemma lease_one (s : t.Supply) (X : Bd (EFin K S ℤ)) :
    ∃ l, (∀ d i, Works t d (X.obj.X i) (t.lease l)) ∧
      ∀ p, 0 < l p → ∃ i, p.val.val ∣ Nat.card (X.obj.X i).obj := by
  obtain ⟨a,b,ha,hb⟩ := X.bounded
  choose l within works using fun i => s.exists_safe _ ((eRack S r).home (X.obj.X i))
  refine ⟨fun p => (Finset.Icc a b).sup fun i => l i p, ?_, ?_⟩
  · intro d i
    by_cases hi : i ∈ Finset.Icc a b
    · exact fun _ => s.safe_mono (works i) (s.anti (fun p =>
        Finset.le_sup (f := fun i => l i p) hi))
    · apply works_zero t s
      rw [Finset.mem_Icc] at hi
      rcases show i < a ∨ b < i from by omega with h|h
      · exact (CochainComplex.isStrictlyGE_iff ..).mp ha i h
      · exact (CochainComplex.isStrictlyLE_iff ..).mp hb i h
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.lt_sup_iff.mp hp
    exact ⟨i, within i p hi.ne'⟩

/-- Choose sufficient layer levels throughout the diagram, refining
towards the targets of arrows, using only primes actually encountered
at the vertex or in its finite past. -/
theorem calendar [FinitePast J] (s : t.Supply) (x : J ⥤ Bd (EFin K S R)) :
    ∃ c : Calendar J S, (∀ d, Keeps t d (paid t s c) x) ∧
      ∀ j p, 0 < c.rent j p →
        ∃ k i, Nonempty (k ⟶ j) ∧ p.val.val ∣ Nat.card ((x.obj k).obj.X i).obj := by
  choose l works within using fun j => lease_one t s ((Bd.map (EFin.ab K S R)).obj (x.obj j))
  let overFinite (j : J) := Fintype.ofFinite (Above j)
  let bill j p := Finset.univ.sup fun k : Above j => l k.val p
  have pays {k j} (f : k ⟶ j) : l k ≤ bill j :=
    fun p => Finset.le_sup (f := fun a : Above j => l a.val p)
      (Finset.mem_univ ⟨k, ⟨f⟩⟩)
  let c : Calendar J S :=
    ⟨bill, fun f p => Finset.sup_le fun a _ => pays (a.property.some ≫ f) p⟩
  refine ⟨c, fun d j i => works_refine t s (works j d i) (s.anti (pays (𝟙 j))), ?_⟩
  intro j p h
  obtain ⟨a, _, h'⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨i, hi⟩ := within a.val p h'
  exact ⟨a.val, i, a.property, hi⟩

/-- No positive cohomology at designated infinite places. -/
def Day (M : EFin K S ℤ) : Prop :=
  ∀ v, t.arch v → ∀ i, 0 < i →
    Subsingleton ((((eRes S r v).obj M).obj).H i)

lemma double : CRep.Double (-1 : (ZMod 4)ˣ) := ⟨by decide, by decide⟩

lemma day_of (s : t.Supply) (M : EFin K S ℤ)
    (h : Odd (Nat.card M.obj) ∨
      ∀ v, t.arch v → Subsingleton (GalAbs v.val.Completion)) :
    Day t M := by
  intro v hv i hi
  let N := ((eRes S r v).obj M).obj
  let χ := (t.mu 4).comp (GalS.loc S r v.val)
  suffices ∃ p, N.tableUnit χ ≫ p = 𝟙 _ by
    obtain ⟨p, hp⟩ := this
    have hz : IsZero ((N.table χ).H i) :=
      ModuleCat.isZero_iff_subsingleton.mpr (N.subsingleton_H_table χ (s.archFaithful v hv) hi)
    have hz' : IsZero (N.H i) := by
      rw [IsZero.iff_id_eq_zero, ← CRep.Hom.H_id, ← hp, CRep.Hom.H_comp,
        hz.eq_of_tgt ((N.tableUnit χ).H i) 0, zero_comp]
    exact ModuleCat.isZero_iff_subsingleton.mp hz'
  rcases h with ho|triv

  · obtain ⟨a,ha⟩ := ho
    refine ⟨(a+1) • N.tableSum χ double, CRep.hom_ext fun x => ?_⟩
    change (a+1) • (x+x) = x
    have hz : Nat.card N • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
    rw [← two_nsmul, ← mul_nsmul, show 2*(a+1) = Nat.card N + 1 by
          change _ = Nat.card M.obj + 1; omega,
        add_nsmul, hz, one_nsmul, zero_add]
  · have := triv v hv
    exact ⟨{
      hom := LinearMap.proj 1
      comm := fun g f => by
        change N.ρ _ (f (1 * χ g)) = N.ρ _ (f 1)
        rw [Subsingleton.elim g 1, map_one χ, mul_one]
      cont := continuous_apply _
    }, rfl⟩

lemma hasZero : HasZeroObject (EFin K S ℤ) := by
  let Z := CRep.of (Representation.trivial ℤ (GalS K S) Unit) continuous_snd
  have adm : Admissible S Z := by
    change SupportedOn S (Nat.card Unit)
    simpa using SupportedOn.one (S := S)
  refine ⟨⟨⟨Z, inferInstanceAs (DiscreteTopology Unit), adm⟩, ?_⟩⟩
  rw [IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _ (CRep.hom_ext fun _ => Subsingleton.elim (α := Unit) ..)

attribute [local instance] hasZero

def ticker : Replay.Duo (EFin K S ℤ) where
  toLayer := mapLayer S (t.mu 4)
  σ := {
    app M := ⟨M.obj.tableDiff (t.mu 4) (-1)⟩
    naturality _ _ f := ObjectProperty.hom_ext _ (CRep.tableDiff_map _ f.hom (-1)).symm
  }
  ε := {
    app M := ⟨M.obj.tableSum (t.mu 4) double⟩
    naturality _ _ f := ObjectProperty.hom_ext _ (CRep.tableSum_map _ double f.hom).symm
  }
  zero' M := ObjectProperty.hom_ext _ ((M.obj.tablePeriodSES (t.mu 4) double).zero)

def pulse := (ticker t).engine

def pulseAug : Replay.Aug (pulse t) := (ticker t).aug

lemma pulse_resolved {D : Type*} [Category* D] [Abelian D] (A : Engine (EFin K S ℤ) D)
    (exactOn : ∀ {x y z : EFin K S ℤ} (f : x ⟶ y) (g : y ⟶ z), CRep.StrictSES f.hom g.hom →
      IsSES (A.F.map f) (A.F.map g)) (M) :
    A.Resolved (pulseAug t) M :=
  (ticker t).resolved A M (exactOn _ _ (M.obj.tableSES (t.mu 4)))
    (exactOn _ _ (M.obj.tablePeriodSES (t.mu 4) double))

lemma works_pulse (s : t.Supply) {d M n} (h : Works t d M n) (i : ℤ) :
    Works t d (((pulse t).F.obj M).X i) n := by
  rcases lt_or_ge i 0 with hi|hi
  · exact works_zero t s _ _ ((pulse t).geX M i hi) _
  lift i to ℕ using hi
  intro hd
  obtain ⟨e,H, ⟨w,⟨zero,triv⟩,μ,μ4⟩, deep⟩ := h hd
  refine ⟨e,H,⟨w, ⟨?_, ?_⟩, μ, μ4⟩, deep⟩
  · exact fun x => funext fun j => zero (x j)
  · intro g hg x
    funext j
    change M.obj.ρ g (x (j * t.mu 4 g)) = x j
    rw [μ4 _ hg, mul_one]
    exact triv _ hg (x j)

lemma day_zero (s : t.Supply) {M} (h : IsZero M) : Day t M := by
  apply day_of t s M
  left
  have := sub_of_zero h
  let : Unique M.obj := uniqueOfSubsingleton 0
  rw [Nat.card_unique]
  exact ⟨0, rfl⟩

lemma day_pulse (s : t.Supply) (M) (i : ℤ) :
    Day t (((pulse t).F.obj M).X i) := by
  rcases lt_or_ge i 0 with hi|hi
  · exact day_zero t s ((pulse t).geX M i hi)
  lift i to ℕ using hi
  intro v hv k hk
  let N := ((eRes S r v).obj M).obj
  let χ := (t.mu 4).comp (GalS.loc S r v.val)
  rw [show ((eRes S r v).obj (((pulse t).F.obj M).X (i:ℤ))).obj = N.table χ from rfl]
  exact CRep.subsingleton_H_table N χ (s.archFaithful v hv) hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
