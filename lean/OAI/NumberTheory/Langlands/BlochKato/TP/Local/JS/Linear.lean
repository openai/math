module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Track

/-!
# Length linearity API

On a Track (running radial slots with SES of sections), any sector
length or joint sector length is proportional to duration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio LinearMap

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric E.R D} {e e' : ℝ →+o D} {K : Set D} {d : D}
  {p : ℕ} [Fact p.Prime] {l : Lit p F e}

abbrev SectionOf (F : Fabric E.R D) (e : ℝ →+o D) (K : Set D) (d : D) (t : ℝ) :=
  ↥((F.slot (insert (e t) K) d).cycles 0)

abbrev Loop (F : Fabric E.R D) (e : ℝ →+o D) (K : Set D) :=
  ∀ (d : D) ⦃t : ℝ⦄, 0 ≤ t → Module.End E.R (SectionOf F e K d t)

structure Refrain (l : Lit p F e) (m : Loop F e K) : Prop where
  comm (d : D) {t} (ht : 0 ≤ t) (a : Light p) : Commute (m d ht) (volume l K d ht a)
  natural {c d : D} (le : c ≤ d) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : F.To (insert (e s) K) c (insert (e t) K) d) :
    m d ht ∘ₗ h.map.cycles 0 = h.map.cycles 0 ∘ₗ m c hs

def Loop.Idem (m : Loop F e K) : Prop :=
  ∀ d ⦃t⦄ (ht : 0 ≤ t), m d ht * m d ht = m d ht

variable {m n : Loop F e K}

omit [IsOrderedAddMonoid D] in
lemma Refrain.mul (h : Refrain l m) (k : Refrain l n) :
    Refrain l (fun d _ ht => m d ht * n d ht) where
  comm d _ ht a := .mul_left (h.comm d ht a) (k.comm d ht a)
  natural le _ _ hs ht i := by
    simp only [Module.End.mul_eq_comp]
    rw [comp_assoc,k.natural le hs ht,←comp_assoc,h.natural le hs ht,comp_assoc]

omit [IsOrderedAddMonoid D] in
lemma via_volume (l : Lit p F e) (K : Set D) (a : Light p) :
    Refrain l (fun d _ ht => volume l K d ht a) where
  comm _ _ _ b := (Commute.all a b).map _
  natural le _ _ _ _ i := sing_natural _ _ _ le i _

omit [IsOrderedAddMonoid D] in
lemma sing_comm {y : Lit p F e'} (h : l.Comm y) (sx : F.Seen e K d) (sy : F.Seen e' K d)
    (a b : Light p) : Commute (sing l sx a) (sing y sy b) :=
  (h sx sy a b).map (DC.End.cyclesRing _ _)

def Overhang (F : Fabric E.R D) (e e' : ℝ →+o D) (K : Set D) : Prop :=
  ∀ d ⦃t⦄, 0 ≤ t → F.Seen e' (insert (e t) K) d

omit [IsOrderedAddMonoid D] in
lemma overhang_self : Overhang F e e K := fun _ _ h => F.seen_insert e h

omit [IsOrderedAddMonoid D] in
lemma overhang_mem {s : ℝ} (hs : 0 ≤ s) (mem : e' s ∈ K) : Overhang F e e' K :=
  fun _ _ _ => F.seen_of_mem _ hs (Set.mem_insert_of_mem _ mem)

omit [IsOrderedAddMonoid D] in
lemma via_overhang {y : Lit p F e'} (h : l.Comm y) (oy : Overhang F e e' K) (b : Light p) :
    Refrain l (fun d _ ht => sing y (oy d ht) b) where
  comm _ _ _ _ := (sing_comm h _ _ _ _).symm
  natural le _ _ _ _ i := sing_natural _ _ _ le i _

variable (tr : Track F e K d) (speed : l.Speed)

def Refrain.signal (h : Refrain l m) : (tr.tape speed).Signal where
  f u := m _ (sub_nonneg.mpr u)
  comm u := by
    rintro _ ⟨a,rfl⟩
    exact h.comm _ _ a
  past_inc u v := h.natural (Track.up _ _ u) _ _ _
  past_cut u v := h.natural le_rfl _ _ _

include tr speed

lemma Track.rank_shift (h : Refrain l m) (hm : Loop.Idem m) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    E.rk (m (d-e u) ht) = t * E.rk (m d zero_le_one) := by
  let r (z : D) (t : ℝ) (ht : 0 ≤ t) := E.rk (m z ht)
  change r _ t ht = t * r d 1 zero_le_one
  have k : u ≤ u+t := le_add_of_nonneg_right ht
  have lin : r (d-e u) _ (sub_nonneg.mpr k) = (u+t-u) *
      r (d-e 0) _ (sub_nonneg.mpr zero_le_one) :=
    (h.signal tr speed).linear (fun _ => hm _ _) k
  simpa using lin

lemma Track.rank_linear (h : Refrain l m) (hm : Loop.Idem m) {t : ℝ} (ht : 0 ≤ t) :
    E.rk (m d ht) = t * E.rk (m d zero_le_one) := by
  let r (z : D) := E.rk (m z ht)
  have lin : r (d-e 0) = t * E.rk (m d zero_le_one) :=
    tr.rank_shift speed h hm ht 0
  rw [map_zero,sub_zero] at lin
  exact lin

lemma Track.len_shift {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (E.length (SectionOf F e K (d-e u) t)).toReal =
      t * (E.length (SectionOf F e K d 1)).toReal := by
  have lin := tr.rank_shift speed (via_volume l K 1)
    (fun _ _ _ => by simp) ht u
  rw [map_one, map_one (volume l K d zero_le_one)] at lin
  rwa [← E.rk_id, ← E.rk_id]

/-- Linear law for total length. -/
lemma Track.len_linear {t : ℝ} (ht : 0 ≤ t) :
    (E.length (SectionOf F e K d t)).toReal =
      t * (E.length (SectionOf F e K d 1)).toReal := by
  have lin := tr.len_shift speed ht 0
  rwa [map_zero,sub_zero] at lin

lemma Track.sector_linear {t : ℝ} (ht : 0 ≤ t) (U : Sector p) :
    E.rk (volume l K d ht U.ind) = t * E.rk (volume l K d zero_le_one U.ind) :=
  tr.rank_linear speed (via_volume l K _) (fun _ _ _ => by rw [← map_mul, Sector.ind_mul_self]) ht

/-- Linear law for a joint sector with a second Light action,
assuming it too is defined on these slots and commutes. -/
lemma Track.pair_linear {y : Lit p F e'} (h : l.Comm y) (oy : Overhang F e e' K)
    {t : ℝ} (ht : 0 ≤ t) (U V : Sector p) :
    E.rk (volume l K d ht U.ind * sing y (oy d ht) V.ind) =
      t * E.rk (volume l K d zero_le_one U.ind * sing y (oy d zero_le_one) V.ind) := by
  refine tr.rank_linear speed ((via_volume l K _).mul (via_overhang h oy _)) ?_ ht
  intro d t ht
  unfold volume
  rw [(sing_comm h _ _ _ _).symm.mul_mul_mul_comm,
    ← map_mul,← map_mul,Sector.ind_mul_self,Sector.ind_mul_self]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
