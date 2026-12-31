module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BandRead

/-!
# Reading prefixes of principal parts

A continuous finite-depth prefix of P is H¹ of the corresponding
slot. We describe the map by an elementary cochain criterion (`Sketch`)
rather than an LES over a directed limit.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

namespace Raft

variable {R : Type} [Ring R]
variable {Z : DC R} {U : Holes → DC R} {C : Curve R}

abbrev Tuple (C : Curve R) (S : Finset VPlace) := ∀ v : ↥S, C.L v

variable (r : Raft Z U) (F : C.Fil) (σ : C.A →ₗ[R] Z)

structure Sketch {S} (d : Holes) (x : Z) (y : Tuple C S) : Prop where
  match_at (v : ↥S) : r.Matches F σ v (d v) x (y v)
  off (v) : v ∉ S → x ∈ r.line v (d v)

def ReadsPrefix (S) (d : Holes) (f : F.P S →ₗ[R] (U d).H 1) :=
  ∀ x y, r.Sketch F σ d x y →
    ∀ z, (r.inc d).f z = Z.d x → f (C.mkP S _ y) = (U d).cls 1 z

def readPrefix (S) (d : Holes) : F.P S →ₗ[R] (U d).H 1 :=
  if h : ∃ f, r.ReadsPrefix F σ S d f then h.choose else 0

variable {r F σ} {S : Finset VPlace} {d : Holes} {x x' : Z} {y y' : Tuple C S}

lemma Sketch.add (h : r.Sketch F σ d x y) (k : r.Sketch F σ d x' y') :
    r.Sketch F σ d (x+x') (y+y') where
  match_at v := (h.match_at v).add (k.match_at v)
  off _ ne := Submodule.add_mem _ (h.off _ ne) (k.off _ ne)

lemma Sketch.sub (h : r.Sketch F σ d x y) (k : r.Sketch F σ d x' y') :
    r.Sketch F σ d (x-x') (y-y') where
  match_at v := (h.match_at v).sub (k.match_at v)
  off _ ne := Submodule.sub_mem _ (h.off _ ne) (k.off _ ne)

lemma Sketch.smul (c : R) (h : r.Sketch F σ d x y) :
    r.Sketch F σ d (c • x) (c • y) where
  match_at v := (h.match_at v).smul c
  off _ ne := Submodule.smul_mem _ _ (h.off _ ne)

namespace On

variable (g : r.On F σ)
include g

lemma tuple_sketch (d : Holes) (y : Tuple C S) :
    ∃ x, r.Sketch F σ d x y ∧ Z.p 0 x = x := by
  choose x p k l using fun v => g.one_match v.val (y v) d
  refine ⟨∑ v, x v, ⟨?_, ?_⟩, by simp [map_sum, p]⟩

  · intro v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have h : ∑ w ∈ Finset.univ.erase v, x w ∈ r.line v (d v) :=
      Submodule.sum_mem _ fun w hw => l _ _ <| by
        intro e; exact (Finset.mem_erase.mp hw).1 (Subtype.ext e.symm)
    simpa using (k v).add (matches_logs h (F.tail _ _).zero_mem)
  · intro v hv
    exact Submodule.sum_mem _ fun w _ => l _ _ (by rintro rfl; exact hv w.prop)

lemma box_of_empty (h : r.Sketch F σ d x y) (k : ∀ v : ↥S, y v ∈ F.tail v (d v)) :
    x ∈ r.box d :=
  g.all_box (by
    intro v
    by_cases hv : v ∈ S
    · exact (g.mem_line_iff (h.match_at ⟨v, hv⟩)).mpr (k _)
    · exact h.off v hv)

lemma sketch_d (h : r.Sketch F σ d x y) :
    ∃ z, (r.inc d).f z = Z.d x :=
  g.all_box (by
    intro v
    by_cases hv : v ∈ S
    · exact g.d_mem (h.match_at ⟨v, hv⟩)
    · exact r.d_line (h.off _ hv))

lemma sketch_cycle {z} (e : (r.inc d).f z = Z.d x) : (U d).d z = 0 :=
  g.inj d (by rw [← DC.Hom.d_f, e, Z.dd, map_zero])

lemma sketch_part (p : Z.p 0 x = x) {z} (e : (r.inc d).f z = Z.d x) :
    (U d).p 1 z = z := g.inc_part (by rw [e]; simp [Z.pd, p])

lemma prefix_spec (hd : Here S d) :
    r.ReadsPrefix F σ S d (r.readPrefix F σ S d) := by
  unfold readPrefix
  split
  · exact Exists.choose_spec _
  rename_i h
  exfalso; apply h
  let P (q : F.P S) (c : (U d).H 1) :=
    ∃ x y, r.Sketch F σ d x y ∧ C.mkP S _ y = q ∧
      ∃ z, (r.inc d).f z = Z.d x ∧ (U d).cls 1 z = c
  suffices ∃ f : F.P S →ₗ[R] (U d).H 1, ∀ x y, P x y ↔ f x = y by
    obtain ⟨f, k⟩ := this
    exact ⟨f, fun x y h z e => (k _ _).mp ⟨x, y, h, rfl, z, e, rfl⟩⟩
  refine exists_linear_graph P ?_ ?_ ?_ ?_
  · intro q
    obtain ⟨y, rfl⟩ := Curve.mkP_surj q
    obtain ⟨x, h, _⟩ := g.tuple_sketch d y
    obtain ⟨z, e⟩ := g.sketch_d h
    exact ⟨_, x, y, h, rfl, z, e, rfl⟩
  · rintro _ _ _ _ ⟨x, y, h, rfl, z, e, rfl⟩ ⟨x', y', k, rfl, z', l, rfl⟩
    exact ⟨_, _, h.add k, map_add .., z+z', by rw [map_add, map_add, e, l],
      DC.cls_add _ _ (g.sketch_cycle e) (g.sketch_cycle l)⟩

  · rintro c _ _ ⟨x, y, h, rfl, z, e, rfl⟩
    exact ⟨_, _, h.smul c, map_smul .., c • z, by rw [map_smul, map_smul, e],
      DC.cls_smul _ _ c (g.sketch_cycle e)⟩
  · rintro _ ⟨x, y, h, u, z, e, rfl⟩
    obtain ⟨a, k, l⟩ := Curve.mkP_zero.mp u
    have m : r.Sketch F σ d (σ a) y :=
      ⟨fun v => by rw [← l]; exact matches_self _,
       fun v hv => by rw [hd _ hv, ← g.tail_iff]; exact F.mem_mer.mp k v hv⟩
    obtain ⟨w, s⟩ := g.box_of_empty (h.sub m) (by simp)
    have : z = (U d).d w :=
      g.inj d (by rw [e, ← DC.Hom.d_f, s, map_sub, show Z.d (σ a) = 0 from (g.cycle a).2, sub_zero])
    rw [this, DC.cls_d]

lemma prefix_exact (hd : Here S d) :
    Function.Exact (F.stack S (F.mer S) d) (r.readPrefix F σ S d) := by
  intro q
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := Curve.mkP_surj q
    obtain ⟨x, k, p⟩ := g.tuple_sketch d y
    obtain ⟨z, e⟩ := g.sketch_d k
    rw [g.prefix_spec hd x y k z e] at h
    obtain ⟨w, pw, rfl⟩ := (U d).exists_primitive 0 rfl (g.sketch_part p e) (g.sketch_cycle e) h
    have m : x - (r.inc d).f w ∈ LinearMap.range σ := by
      rw [g.range]
      refine ⟨Submodule.sub_mem _ p ((r.inc d).homog pw), ?_⟩
      change Z.d _ = 0
      rw [map_sub, DC.Hom.d_f, e, sub_self]
    obtain ⟨a, ha⟩ := m
    have kw := r.box_line (show (r.inc d).f w ∈ r.box d from ⟨w, rfl⟩)
    have k₁ : a ∈ F.mer S := F.mem_mer.mpr fun v hv =>
      by rw [g.tail_iff, ha, ← hd v hv]; exact Submodule.sub_mem _ (k.off _ hv) (kw _)
    have k₂ (v : ↥S) : y v - C.ev v a ∈ F.tail v (d v) :=
      (g.mem_line_iff ((k.match_at v).sub (matches_self _))).mp
        (by rw [ha, sub_sub_cancel]; exact kw _)

    refine ⟨fun v => ⟨_, k₂ v⟩, ?_⟩
    change C.mkP _ _ (y - fun v : ↥S => C.ev v a) = _
    rw [map_sub]
    have : C.mkP S (F.mer S) (fun v => C.ev v a) = 0 :=
      Curve.mkP_zero.mpr ⟨a, k₁, fun _ => rfl⟩
    rw [this, sub_zero]
  · rintro ⟨y, rfl⟩
    have k : r.Sketch F σ d 0 (S:=S) (fun v => y v) :=
      ⟨fun v => matches_logs (Submodule.zero_mem _) (y v).prop, fun _ _ => Submodule.zero_mem _⟩
    exact (g.prefix_spec hd _ _ k 0 (by simp)).trans (DC.cls_zero ..)

lemma prefix_surj (hd : Here S d) (ne : S.Nonempty) :
    Surjective (r.readPrefix F σ S d) := by
  intro q
  obtain ⟨z, p, h, rfl⟩ := (U d).exists_cls q
  obtain ⟨v, hv⟩ := ne
  obtain ⟨c, b⟩ := g.rates
  obtain ⟨t, l, k⟩ := less_charge d v (-c)
  have le : alter d v t ≤ d := cases_at v (by simpa) (fun _ neq => by simp [neq])
  have hz : (r.inc d).f z ∈ r.box d := ⟨z, rfl⟩
  obtain ⟨x, hx, px, e⟩ := g.fill (b.hot _ k)
    ⟨(r.inc d).homog p, (r.inc d).cycle h⟩ (r.anti le hz)
  choose y m using fun w : ↥S => g.has_match px (show Z.d x ∈ r.line w (d w) from
    e ▸ r.box_line hz w)
  refine ⟨_, g.prefix_spec hd x y ⟨m, ?_⟩ z e.symm⟩
  intro w hw
  have neq : w ≠ v := by rintro rfl; exact hw hv
  simpa [neq] using r.box_line hx w

lemma prefix_cases (hd : Here S d) (p : F.P S) :
    ∃ x y, r.Sketch F σ d x y ∧ C.mkP S _ y = p ∧
      ∃ z, (r.inc d).f z = Z.d x ∧ (U d).d z = 0 ∧
        r.readPrefix F σ S d p = (U d).cls 1 z := by
  obtain ⟨y, rfl⟩ := Curve.mkP_surj p
  obtain ⟨x, h, _⟩ := g.tuple_sketch d y
  obtain ⟨z, e⟩ := g.sketch_d h
  exact ⟨x, y, h, rfl, z, e, g.sketch_cycle e, g.prefix_spec hd x y h z e⟩

end On
end Raft
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
