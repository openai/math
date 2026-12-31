module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Hydrate

/-!
# Premium for opening a chopped mark
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Studio Studio.Fabric Scale DC

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {d e : D}
variable {a b : D}

namespace Studio.Fabric

theorem through (ha : 0 ≤ a) (hb : 0 ≤ b) (paid : d+b ≤ e) (g : F.Guard K (b+a)) :
    F.To (insert a K) d K e := by
  have de : d ≤ e := (le_add_of_nonneg_right hb).trans paid
  refine ⟨F.mono de, ?_⟩
  rw [F.den_insert ha, sup_le_iff]
  refine ⟨(g.le _).trans (F.den_mono K ?_), F.den_mono K de⟩
  rwa [show d-a+(b+a) = d+b by abel]

theorem through_cut (p : F.To (insert a K) d K e) (de : d ≤ e) (i)
    (z : (F.slot K d).H i) :
    p.map.H i ((F.cut K a d).H i z) = (F.up K de).H i z := by
  have : p.map.comp (F.cut K a d) = F.up K de :=
    Hom.ext_apply ((F.to_res (Set.subset_insert a K) d).map_trans p)
  rw [← LinearMap.comp_apply, ← Hom.comp_H, this]

theorem compress_cut (k : F.CRT a (b-a)) (K d i) (z : (F.slot K d).H i) :
    ((k.compress K).map d).H i ((F.cut K b d).H i z) = (F.cut K a d).H i z := by
  have : ((k.compress K).map d).comp (F.cut K b d) = F.cut K a d :=
    Hom.ext_apply ((F.to_res (Set.subset_insert b K) d).map_trans ((k.compress K).to d))
  rw [← LinearMap.comp_apply, ← Hom.comp_H, this]

end Studio.Fabric
end

namespace CX.Dock

variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i j : ℤ}
variable {m : Dock U P X} {Use : Fabric E.R (HD I K) → Prop}

theorem Pair.up_inv {v : P.co s d i} {w : X.co s d i} (h : d ≤ e)
    (kp : Injective ((P.F.up s h).H i)) (kx : Injective ((X.F.up s h).H i))
    (ku : Surjective ((U.F.up s h).H i))
    (pair : m.Pair ((P.F.up s h).H i v) ((X.F.up s h).H i w)) :
    m.Pair v w := by
  obtain ⟨z,hv,hw⟩ := pair
  obtain ⟨y,rfl⟩ := ku z
  exact ⟨y, kp ((square_H (m.p.every_up s h) i y).symm.trans hv),
    kx ((square_H (m.x.every_up s h) i y).symm.trans hw)⟩

theorem Pair.expand {a b : HD I K} {v : P.co (insert a s) d i} {w : X.co (insert a s) d i}
    (pair : m.Pair v w)
    (ku : U.F.CRT a (b-a)) (kp : P.F.CRT a (b-a)) (kx : X.F.CRT a (b-a)) :
    m.Pair ((kp.expand s d).H i v) ((kx.expand s d).H i w) := by
  unfold CRT.expand
  rw [Hom.comp_H, Hom.comp_H, LinearMap.comp_apply, LinearMap.comp_apply]
  apply Pair.transport _ (sub_le_self _ kp.right) (ku.spread _ _)
  apply Pair.up_inv (sub_le_self d kp.right)
    (Hom.quasi_of_bijective _ (kp.notchBij s d) i).1
    (Hom.quasi_of_bijective _ (kx.notchBij s d) i).1
    (Hom.quasi_of_bijective _ (ku.notchBij s d) i).2
  rwa [Hom.H_inv_H, Hom.H_inv_H]

theorem Pair.sum {ι : Type*} (v : ι → P.co s d i) (w : ι → X.co s d i) (t : Finset ι)
    (h : ∀ j, m.Pair (v j) (w j)) :
    m.Pair (∑ j ∈ t, v j) (∑ j ∈ t, w j) := by
  choose z hv hw using h
  exact ⟨∑ j ∈ t, z j, by simp [map_sum, hv], by simp [map_sum, hw]⟩

variable {b : I.Blocks} {A q : HP I K} {x : ℕ} {r c : HD I K}

/-- A way to access the chord at price `c`: chop an anchor and raise the fee,
so the raise factors through that mark. -/
structure Eye (Use : Fabric E.R (HD I K) → Prop) (s : Set (HD I K))
    (b : I.Blocks) (A q : HP I K) (x : ℕ) (c : HD I K) : Prop where
  chop : Chop b A q
  crt : ∀ F, Use F → F.CRT (mark x q) (mark x A - mark x q)
  guard : ∀ F, Use F → F.Guard s (c + mark x A)
  premium : 0 ≤ c
  spread : Spread b.ν s

namespace Eye

variable (h : Eye Use s b A q x c)
  (hm : m.Rocks Use) (hp : P.spin.Tuned) (hx : X.spin.Tuned)

include h

private theorem formula (hp : P.spin.Tuned) (p : Use P.F) (hd : Laid b.ν d)
    (v : P.co s d i) :
    (P.spin.act b.ν (insert (mark x A) s) d).H i
      (((h.crt _ p).expand s d).H i
        ((P.F.cut s (mark x q) d).H i ((P.spin.act b.ν s d).H i v))) =
      (P.F.cut s (mark x A) d).H i ((P.spin.act b.ν s d).H i v) := by
  have eq : (P.spin.act b.ν (insert (mark x A) s) d).H i ((P.F.cut s (mark x A) d).H i v) =
      (P.F.cut s (mark x A) d).H i ((P.spin.act b.ν s d).H i v) :=
    square_H (P.spin.act_res _ (.insert (h.chop.laid.mark x) h.spread) hd) i v
  rw [← compress_cut (h.crt _ p), ← eq]
  exact hp.hydrate h.chop _ h.spread hd _

include hm hp hx

/-- Pairing the piece is enough. -/
theorem transfer (hd : Laid b.ν d) (de : d ≤ e) (paid : d+c ≤ e)
    (v : P.co s d i) (w : X.co s d i)
    (pair : m.Pair ((P.F.cut s (mark x q) d).H i ((P.spin.act b.ν s d).H i v))
      ((X.F.cut s (mark x q) d).H i ((X.spin.act b.ν s d).H i w))) :
    m.Pair ((P.F.up s de).H i ((P.spin.act b.ν s d).H i v))
      ((X.F.up s de).H i ((X.spin.act b.ν s d).H i w)) := by
  have a (F) (k : Use F) : F.To (insert (mark x A) s) d s e :=
    through ((h.crt _ k).left.trans (sub_nonneg.mp (h.crt _ k).right))
      h.premium paid (h.guard _ k)
  rw [← through_cut (a _ hm.pUse), ← through_cut (a _ hm.xUse)]
  apply Pair.transport _ de (a _ hm.uUse)
  rw [← h.formula hp hm.pUse hd, ← h.formula hx hm.xUse hd]
  apply Pair.act _ hm hd
  exact pair.expand (h.crt _ hm.uUse) _ _

variable {g : P.F.Op P.F s r} {g' : X.F.Op X.F s r}
  {z : ∀ n, I n → ℤ} {v : P.co s d i} {w : X.co s d i}

omit h hm hp hx in
private theorem read {a : HD I K}
    (hz : Batch.QEntries z) (hr : 0 ≤ r)
    (eq : g.cut (Set.subset_insert a s) = ((P.spin.single z hz).cut (Set.empty_subset _)).pay hr)
    (de : d+r ≤ e) (de' : d ≤ e) (v : P.co s d i) :
    (P.F.cut s a e).H i ((g.map de).H i v) =
      (P.F.up (insert a s) de').H i
        ((P.spin.act (I.diag z hz) _ d).H i ((P.F.cut s a d).H i v)) := by
  unfold cut
  rw [← LinearMap.comp_apply, ← Hom.comp_H, ← Op.cut_res, eq, Hom.comp_H,
    LinearMap.comp_apply, Op.pay_map, P.spin.act_single, Op.diag]
  generalize (P.F.res _ d).H i v = y
  rw [← LinearMap.comp_apply, ← Hom.comp_H, Op.post]

theorem match_ν (hr : 0 ≤ r) (de : d+r ≤ e) (paid : d+r+c ≤ e)
    (hd : Laid b.ν d) (he : Laid b.ν e) (hf : Laid b.ν r)
    (st : g.Stirs P.spin P.spin b.ν) (st' : g'.Stirs X.spin X.spin b.ν)
    (hz : Batch.QEntries z)
    (eq : g.cut (Set.subset_insert (mark x q) s) =
      ((P.spin.single z hz).cut (Set.empty_subset _)).pay hr)
    (eq' : g'.cut (Set.subset_insert (mark x q) s) =
      ((X.spin.single z hz).cut (Set.empty_subset _)).pay hr)
    (pair : m.Pair v w) :
    m.Pair ((P.spin.act b.ν s e).H i ((g.map de).H i v))
      ((X.spin.act b.ν s e).H i ((g'.map de).H i w)) := by
  have hd' := hd.add hf
  have up (Y : Hull E I K) (g : Y.F.Op Y.F s r) (v : Y.co s d i) :
      (Y.spin.act b.ν s e).H i ((g.map de).H i v) =
       (Y.F.up s de).H i ((Y.spin.act b.ν s (d+r)).H i ((g.map le_rfl).H i v)) := by
    rw [← g.post (le_refl (d+r)) de, Hom.comp_H, LinearMap.comp_apply]
    exact square_H (Y.spin.act_up de h.spread hd' he) i _
  rw [up, up X]
  apply h.transfer hm hp hx hd' de paid
  rw [st.H _ hd hd', st'.H _ hd hd',
      read hz hr eq _ (le_add_of_nonneg_right hr), read hz hr eq' _ (le_add_of_nonneg_right hr)]
  exact (((pair.act hm hd).res (Set.subset_insert _ _)).act hm (.diag z hz)).up _

end Eye

theorem pair_e_of_ν (hm : m.Rocks Use) (b : I.Blocks)
    {g : P.co s d i →ₗ[E.R] P.co t e j} {g' : X.co s d i →ₗ[E.R] X.co t e j}
    (ht : Spread b.ν t) (he : Laid b.ν e)
    (hg : P.spin.Dots P.spin g) (hg' : X.spin.Dots X.spin g')
    (f : ∀ v w, m.Pair v w → m.Pair
      ((P.spin.act b.ν t e).H j (g v)) ((X.spin.act b.ν t e).H j (g' w)))
    {v w} (pair : m.Pair v w) :
    m.Pair ((P.spin.act I.e t e).H j (g v)) ((X.spin.act I.e t e).H j (g' w)) := by
  rw [← P.spin.e_factor b ht he, ← X.spin.e_factor b ht he, hg (x := v), hg' (x := w)]
  exact (f _ _ (pair.act hm .e)).act hm .e

theorem pair_τ_of_ν (hm : m.Rocks Use) (b : I.Blocks)
    (hs : Spread I.all s) (hd : Laid I.all d)
    {v : P.co s d i} {w : X.co s d i}
    (pair : m.Pair ((P.spin.act b.ν s d).H i v) ((X.spin.act b.ν s d).H i w)) :
    m.Pair ((P.spin.act I.τ s d).H i v) ((X.spin.act I.τ s d).H i w) := by
  rw [← P.spin.τ_factor b hs hd, ← X.spin.τ_factor b hs hd]
  exact pair.act hm (hd.of_all _)

end CX.Dock
end OAI.NumberTheory.Langlands.BlochKato.TP
