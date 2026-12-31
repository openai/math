module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Ping

/-!
# Sampling from a chopped mark
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Hull

open Function DC Studio Scale Studio.Fabric Studio.Fabric.Op

variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {ι J : Type} [Fintype ι]
variable (X : Hull E I K)
variable {s t : Set (HD I K)} {d e : HD I K} {i : ℤ}
variable {a r : HD I K} {f : I.Mix}
variable (g : Matrix J ι (X.F.Op X.F {a} r))

local notation "G" => mpop g
local notation "M" => X.F.Monic
local notation "A" => X.spin.act

abbrev Stirring : Prop := ∀ f j k, (g j k).Stirs X.spin X.spin f

def Burst (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  ∀ w : J → X.co s d i, (∀ j, w j ∈ X.dot s d i) → ∃ x, G s d i x = w

variable (st : X.Stirring g)

include st in
theorem mpop_act (hs : Spread f s) (hd : Laid f d) (ha : Laid f a) (hr : Laid f r)
    (i x j) :
    (A f s d).H i (G s d i x j) =
      G s d i (fun k => (A f _ _).H (i-1) (x k)) j := by
  exact congrFun (X.take_stirs g f (st f) hs hd ha hr i x).symm j

theorem mpop_up (u : M s a) (de : d ≤ e)
    (surj : Surjective ((X.F.up s de).H i)) (gen : Surjective (G s d i)) :
    Surjective (G s e i) := by
  intro w
  choose v hv using fun j => surj (w j)
  obtain ⟨x,rfl⟩ := gen v
  exact ⟨_, (mpop_hop g u u (.up de) (.up de) i x).trans (funext hv)⟩

variable {b : I.Blocks} {Q q : HP I K} {x : ℕ}
local notation "L" => insert (mark x Q) s
local notation "S" => insert (mark x q) s
local notation "D" => mark x Q - mark x q

theorem pieceHop (k : X.F.CRT (mark x q) D) : X.F.Hop S L (d-D) d := by
  refine ⟨sub_le_self _ k.right, fun z => ?_⟩
  rw [sub_add_eq_add_sub]
  exact k.spread _ _

include st

theorem burst_chop (h : X.spin.Tuned) (c : Chop b Q q)
    (k : X.F.CRT (mark x q) D)
    (hs : Spread b.ν s) (hd : Laid b.ν d) (ha : Laid b.ν a) (hr : Laid b.ν r)
    (u : M S a) (v : M L a)
    (gen : Surjective (G S (d-D) i)) : X.Burst g L d i := by
  intro w hw
  choose y hy using fun j => h.lift_piece c k hs hd (w j)
  obtain ⟨z,rfl⟩ := gen y
  let p : X.F.Hop S L (d-D) d := X.pieceHop k
  have : ∃ z, ∀ j, (A b.ν L d).H i (G L d i z j) = (A b.ν L d).H i (w j) :=
    ⟨_, fun j => (congrArg ((A _ _ _).H i) (congrFun (mpop_hop g u v p p i z) j)).trans (hy j)⟩
  obtain ⟨z,hz⟩ := this
  have l : Spread b.ν L := .insert (c.laid.mark _) hs
  have hy' (j) : (A I.e _ _).H i ((A b.ν L d).H i (G L d i z j)) = w j := by
    have eq := X.spin.e_factor b l hd (w j)
    rw [X.spin.mem_dot.mp (hw j)] at eq
    exact (congrArg _ (hz j)).trans eq
  simp_rw [X.mpop_act g st l hd ha hr, X.mpop_act g st .e .e .e .e] at hy'
  exact ⟨_, funext hy'⟩

theorem burst_cut (u : M s a) (v : M t a) (sub : s ⊆ t)
    (mono : Set.InjOn ((X.F.res sub d).H i) (X.dot s d i))
    (surj : Surjective ((X.F.res (Set.insert_subset_insert (a := a) sub) (d-r+a)).H (i-1)))
    (gen : X.Burst g t d i) : X.Burst g s d i := by
  intro w hw
  obtain ⟨y, hy⟩ := gen _ (fun j => (X.spin.dots_res sub d i).maps (hw j))
  choose z hz using fun k => surj (y k)
  rw [← funext hz] at hy
  have eq (j) : (X.F.res sub d).H i (G s d i z j) = (X.F.res sub d).H i (w j) :=
    congrFun ((mpop_hop g u v (.cut sub) (.cut sub) i z).symm.trans hy) j
  have he (j) : (A I.e _ _).H i (G s d i z j) = w j := by
    apply mono (X.spin.act_e_mem _) (hw j)
    rw [← X.spin.dots_res, eq, X.spin.dots_res, X.spin.mem_dot.mp (hw j)]
  simp_rw [X.mpop_act g st .e .e .e .e] at he
  exact ⟨_, funext he⟩

omit st

abbrev whistle (s : Set (HD I K)) (d : HD I K) (i : ℤ) :=
  X.ping (mcut g (layer a s)) (Set.subset_insert a s) (le_refl (d+r)) i

abbrev Loud (s : Set (HD I K)) (d : HD I K) (i : ℤ) :=
  X.Clear (mcut g (layer a s)) (Set.subset_insert a s) (le_refl (d+r)) i

local notation "W" => X.whistle g

theorem whistle_hop (a0 : 0 ≤ a) (h : X.F.Hop s t d e) (i v j) :
    W t e i (fun k => h.run.map.H i (v k)) j =
      ((h.ins a0).add r).run.map.H i (W s d i v j) := by
  have eq (v) : (X.F.cut t a e).H i (h.run.map.H i v) =
      (h.ins a0).run.map.H i ((X.F.cut s a d).H i v) :=
    square_H (h.run.delta_sq (X.F.to_res (Set.subset_insert ..) _) (X.F.to_res (Set.subset_insert ..) _) _) i _
  simp only [whistle, ping, LinearMap.comp_apply, mh_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (((g j k).cut (layer a t)).map le_rfl).H i ((X.F.cut t a e).H i (h.run.map.H i (v k))) = _
  rw [eq]
  exact square_H ((g j k).cut_hop (layer a s) (layer a t) (h.ins a0) ((h.ins a0).add r) le_rfl le_rfl) i _

theorem whistle_zero (a0 : 0 ≤ a) (h : X.F.Hop s t d e)
    {v} (hz : W s d i v = 0)
    (det : Injective (W t e i)) (k : ι) : h.run.map.H i (v k) = 0 := by
  have eq : (fun k => h.run.map.H i (v k)) = 0 := by
    apply det
    rw [map_zero]
    funext j
    rw [X.whistle_hop g a0 h, hz, Pi.zero_apply, Pi.zero_apply, map_zero]
  exact congrFun eq k

theorem whistle_up (a0 : 0 ≤ a) (de : d ≤ e) (inj : Injective ((X.F.up s de).H i))
    (det : Injective (W s e i)) : Injective (W s d i) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext k
  exact inj ((X.whistle_zero g a0 (.up de) hv det k).trans (map_zero _).symm)

include st in
theorem loud_chop (a0 : 0 ≤ a) (h : X.spin.Tuned) (c : Chop b Q q)
    (k : X.F.CRT (mark x q) D)
    (hs : Spread b.ν s) (hd : Laid b.ν d) (ha : Laid b.ν a) (hr : Laid b.ν r)
    (det : Injective (W S d i)) : X.Loud g L d i := by
  intro v hv hz
  have l : Spread b.ν L := .insert (c.laid.mark _) hs
  have hz' : W L d i (fun j => (A b.ν L d).H i (v j)) = 0 := by
    unfold whistle
    funext j
    rw [X.ping_act (mcut g (layer a L)) _ _ _ (.insert ha l) hd (hd.add hr)
      (fun j k => (st _ j k).cut (layer a L)), hz, Pi.zero_apply, map_zero]
  have p : X.F.Hop L S d d := ⟨le_rfl, fun _ => (k.compress _).to _⟩
  funext j
  have he : ((k.compress s).map d).H i ((A b.ν L d).H i (v j)) = 0 :=
    X.whistle_zero g a0 p hz' det j
  have hn := h.hydrate c k hs hd (v j)
  dsimp only at hn
  rw [he, map_zero, map_zero] at hn
  have eq := X.spin.e_factor b l hd (v j)
  rw [X.spin.mem_dot.mp (hv j), ← hn, map_zero] at eq
  exact eq.symm

theorem loud_delta {b} {j : ℤ} (p : X.F.Pierce s t b) (de : d+b = e)
    (u : M (insert a s) b) (ij : i+1 = j)
    (surj : X.dot s d j ≤ LinearMap.range (X.F.delta s t d e i j))
    (inj : Injective (X.F.delta (insert a s) (insert a t) (d+r) (e+r) i j))
    (loud : X.Loud g t e i) : X.Loud g s d j := by
  have q : X.F.Pierce (insert a s) (insert a t) b :=
    ⟨u,by rw [Set.insert_comm, p.ins]⟩
  have dr : d+r+b = e+r := by rw [add_right_comm, de]
  intro v hv hz
  choose w hw he using fun k => (X.spin.dots_delta s t d e i j).lift (hv k) (surj (hv k))
  have : w = 0 := by
    apply loud w hw
    funext k
    apply inj
    rw [Pi.zero_apply, map_zero]
    have eq := mh_cut_delta g (layer a s) (q.row de) (q.row dr) le_rfl le_rfl ij
      (fun k => (X.F.res (Set.subset_insert a t) e).H i (w k)) k
    simp_rw [(p.row de).delta_res ij (q.row de) (Set.subset_insert ..), he] at eq
    exact eq.symm.trans (congrFun hz k)
  subst w
  funext k
  rw [← he, Pi.zero_apply, Pi.zero_apply, map_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Hull
