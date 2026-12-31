module

public import OAI.Geometry.Langlands.EF.Shrink.Basket.Operations

/-!
# Depth and clumps for repacking
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Basket

variable {d k : ℕ} (A : Basket d k) {T : Type} [Fintype T]
variable {f : ∀ G, A.Obj G → T}

/-- Append local metadata to the key, e.g. depth. Then a pattern can use
this as a tile parameter. Objects are unchanged. -/
abbrev tag (hf : A.Here f) : Basket d k where
  Key := A.Key × T
  Obj := A.Obj
  root := A.root
  key := fun {G} x => (A.key x, f G x)
  ext h e := A.ext h (Prod.mk.inj e).1
  copies := by
    obtain ⟨r, hr⟩ := A.copies
    obtain ⟨s, hs⟩ := hf
    refine ⟨max r s, fun G H x v h => ?_⟩
    obtain ⟨y, rfl, hk⟩ := hr G H x v (Base.view_mono (le_max_left ..) h)
    exact ⟨y, rfl, Prod.ext hk (hs ⟨hk, Base.view_mono (le_max_right ..) h.symm⟩)⟩

theorem reach_untag (hf : A.Here f) : (A.tag hf).Reach A (fun _ x => x) :=
  .rooted _ _ (fun _ _ => rfl) ((A.tag hf).here_key.map Prod.fst)

end Basket

namespace Shape.Repack
open Basket

variable {d k : ℕ}

/-! ## Truncated distance to a mark -/

variable (G : Base d k)

def Within (v : G.V) (n : ℕ) : Prop :=
  k ≤ n ∨ ∃ (w : Base.Walk d) (u : G.V), w.length ≤ n ∧ G.follow w v = some u ∧ G.mark u = true

theorem within_exists (v : G.V) : ∃ n, Within G v n :=
  ⟨k, .inl le_rfl⟩

open scoped Classical in
def depth (v : G.V) : ℕ := Nat.find (within_exists G v)

theorem within (v : G.V) : Within G v (depth G v) := by
  classical
  exact Nat.find_spec (within_exists G v)

theorem depth_le {v : G.V} {n} (h : Within G v n) : depth G v ≤ n := by
  classical
  exact Nat.find_min' (within_exists G v) h

theorem depth_max (v : G.V) : depth G v ≤ k := depth_le G (.inl le_rfl)

theorem depth_zero (v : G.V) (h : G.mark v = true) : depth G v = 0 :=
  Nat.eq_zero_of_le_zero <| depth_le G (.inr ⟨[], v, le_refl 0, rfl, h⟩)

theorem depth_step {i : Base.Letter d} {v u : G.V} (h : G.step i v = some u) :
    depth G v ≤ depth G u + 1 := by
  apply depth_le
  rcases within G u with hk | ⟨w, z, len, hu, hz⟩
  · exact .inl (Nat.le_succ_of_le hk)
  · exact .inr ⟨i :: w, z, Nat.succ_le_succ len, by rw [Base.follow_cons, h]; exact hu, hz⟩

theorem depth_here (d k : ℕ) : (vertex d k).Here depth := by
  have aux (G H : Base d k) (x y) (h : G.view k x = H.view k y) :
      depth H y ≤ depth G x := by
    apply depth_le
    rcases within G x with hk | ⟨w, z, len, hx, hz⟩
    · exact .inl hk
    · obtain ⟨u, hu, hv⟩ := Base.view_follow (s := 0) h (by simpa using len.trans (depth_max G x)) hx
      exact .inr ⟨w, u, len, hu, (congrArg Prod.fst (Base.view_label hv)).symm.trans hz⟩
  exact ⟨k, fun h => le_antisymm (aux _ _ _ _ h.view.symm) (aux _ _ _ _ h.view)⟩

/-- Common depth for an arc. -/
def common (p : G.Arc) : Fin (k + 1) :=
  ⟨min (depth G p.1) (depth G (G.rot p).1),
   Nat.lt_succ_of_le ((min_le_left ..).trans (depth_max G _))⟩

theorem common_src (p : G.Arc) : (common G p).val ≤ depth G p.1 :=
  min_le_left ..

theorem common_dst (p : G.Arc) : (common G p).val ≤ depth G (G.rot p).1 :=
  min_le_right ..

theorem le_common (p : G.Arc) :
    depth G p.1 ≤ (common G p).val + 1 ∧
    depth G (G.rot p).1 ≤ (common G p).val + 1 := by
  have h : G.step (false, p.2, (G.rot p).2) p.1 = some (G.rot p).1 :=
    (G.step_eq_some ..).mpr rfl
  have h₁ := depth_step G h
  have h₂ := depth_step G ((G.step_reverseLetter ..).mpr h)
  dsimp only [common]
  omega

theorem common_here (d k : ℕ) : (arc d k).Here common := by
  have hs := (depth_here d k).comp (arc d k).reach_root
  obtain ⟨r, hr⟩ := (hs.pair (hs.comp (reach_rot d k))).map (fun p => min p.1 p.2)
  exact ⟨r, fun h => Fin.ext (hr h)⟩

/-! ## Prefix projection

A clump is represented by its element with the lowest bits zeroed out. -/

def cut (a : ℕ) (c : Copies k) : Copies k :=
  fun i => if i.val < a then 0 else c i

@[simp] theorem cut_zero_depth (c : Copies k) : cut 0 c = c := by
  ext i; simp [cut]

@[simp] theorem cut_top (c : Copies k) : cut k c = 0 := by
  ext i; simp [cut]

theorem cut_twice {a b : ℕ} (le : a ≤ b) (c : Copies k) :
    cut b (cut a c) = cut b c := by
  funext i
  by_cases h : i.val < b
  · simp [cut, h]
  · simp [cut, h, not_lt.mpr (le.trans (not_lt.mp h))]

@[simp] theorem cut_cut (a : ℕ) (c : Copies k) : cut a (cut a c) = cut a c :=
  cut_twice le_rfl c

theorem cut_eq_of_le {a b : ℕ} (le : a ≤ b) {c c' : Copies k}
    (h : cut a c = cut a c') : cut b c = cut b c' := by
  rw [← cut_twice le c, h, cut_twice le]

theorem cut_add (a : ℕ) (c d : Copies k) : cut a (c + d) = cut a c + cut a d := by
  funext i
  by_cases h : i.val < a <;> simp [cut, h]

def bit (a : ℕ) (c : Copies k) : ZMod 2 :=
  if h : a < k then c ⟨a, h⟩ else 0

/-- An extra bit disambiguates clumps when comparing neighboring depths. -/
theorem cut_step {a b : ℕ} (le : b ≤ a + 1) {c c' : Copies k}
    (h : cut b c = cut b c') (hb : bit a c = bit a c') :
    cut a c = cut a c' := by
  funext i
  rcases lt_trichotomy i.val a with lt | eq | gt
  · simp [cut, lt]
  · subst a
    simpa [cut, bit] using hb
  · simpa [cut, not_lt.mpr (le.trans gt), not_lt.mpr gt.le] using congrFun h i

/-! ## Merging old sites -/

theorem sites_here (d k : ℕ) :
    (old d k).Here (fun G v => cut (depth G v.1) v.2 = v.2) :=
  (((depth_here d k).comp (old d k).reach_root).pair (old d k).here_key).map
    fun p => cut p.1 p.2 = p.2

abbrev sites (d k : ℕ) := (old d k).sub (sites_here d k)

def send (v : G.Old) : (sites d k).Obj G :=
  ⟨(v.1, cut (depth G v.1) v.2), cut_cut ..⟩

theorem reach_send (d k : ℕ) : (old d k).Reach (sites d k) send :=
  .rooted _ _ (fun _ _ => rfl)
    ((((depth_here d k).comp (old d k).reach_root).pair (old d k).here_key).map
      (fun p => cut p.1 p.2))

theorem send_eq (v : G.V) (c c' : Copies k) :
    send G (v,c) = send G (v,c') ↔ cut (depth G v) c = cut (depth G v) c' := by
  simp [send]

/-- An address for a site: if depth is large, just the vertex. Otherwise,
send an inverse walk from a mark and the copy label. -/
theorem few_sites :
    Fintype.card ((sites d k).Obj G) ≤ Fintype.card G.V +
      Fintype.card (Base.Trail d k × Copies k) * Fintype.card {v // G.mark v = true} := by
  rw [← Fintype.card_prod, ← Fintype.card_sum]
  apply Fintype.card_le_of_surjective
    (Sum.elim (fun v => send G (v, 0))
      (fun p => send G ((G.follow p.1.1.word p.2.val).getD p.2.val, p.1.2)))
  rintro ⟨⟨v,c⟩, hc⟩
  change cut (depth G v) c = c at hc
  rcases within G v with h | ⟨w, u, le, hv, hu⟩
  · refine ⟨Sum.inl v, Subtype.ext (Prod.ext rfl ?_)⟩
    change cut (depth G v) 0 = c
    rw [← hc, le_antisymm (depth_max G v) h, cut_top, cut_top]
  · have len : (Base.rev w).length ≤ k := by
      rw [Base.length_rev]
      exact le.trans (depth_max G v)
    refine ⟨Sum.inr ((⟨_, len⟩, c), ⟨u, hu⟩), ?_⟩
    change send G ((G.follow (Base.rev w) u).getD u, c) = _
    rw [(G.follow_rev ..).mpr hv]
    exact Subtype.ext (Prod.ext rfl hc)

end Shape.Repack

end OAI.Geometry.Langlands.EF.Shrink
