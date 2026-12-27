module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orthogonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Programs

/-!
# Presentation operations

Semantic inclusion, restriction and projection. No volume yet.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat

variable {A B C D : Slot} {e : Env}

namespace Program

variable (x y : Program e A) (z : Program e B)

theorem pull_change (u : BasisChange A B) :
    pull u.mat x = push u.inv x :=
  calc
    _ = push u.inv (push u.mat (pull u.mat x)) := by simp
    _ = _ := by rw [push_pull _ _ u.mi]

theorem push_change (u : BasisChange B A) :
    push u.mat x = pull u.inv x := (pull_change _ u.symm).symm

theorem sum_le_push (v : Program e (A + B)) :
    x.sum z ≤ v ↔ push (inl A B ℂ) x ≤ v ∧ push (inr A B ℂ) z ≤ v := sup_le_iff

theorem sum_mono {x y : Program e A} {z w : Program e B}
    (h : x ≤ y) (k : z ≤ w) : x.sum z ≤ y.sum w :=
  sup_le_sup (push_mono _ h) (push_mono _ k)

theorem push_extend_le (f : Op B A) (g : Op C B) (t : Program e C) :
    push g (x.extend f z) ≤ t ↔ push (g ◆ f) x ≤ t ∧ push g z ≤ t := by
  rw [extend, push_sup, push_push, sup_le_iff]

end Program

open Program

namespace Env

variable (e)

theorem mem_gen (G : e.Gen A) (c : PProbe e) (v) :
    v ∈ e.gen G c ↔ ∃ f, e.Link G.lay c.lay f ∧ G.row ◆ f ◆ c.noise = v := Iff.rfl

theorem sends (G : e.Gen A) (H : e.Gen B) (f : Op B A) :
    (e.gen G).push f ≤ e.gen H ↔ G.Sends H f := by
  rw [push_le]
  constructor
  · intro h
    let c : PProbe e := ⟨_, G.lay, G.col, 1⟩
    have hv : G.row ∈ e.gen G c :=
      ⟨1, e.law.layers.one _, by simp [c]⟩
    obtain ⟨k, hk, he⟩ := h c hv
    exact ⟨k, hk, by simpa [c] using! he.symm⟩
  · rintro ⟨k, hk, he⟩ c v ⟨l, hl, rfl⟩
    rw [mem_pull]
    refine ⟨_, e.law.layers.mm hk hl, ?_⟩
    rw [mm_assoc k, ←mm_assoc f, he, mm_assoc]

theorem gen_le (G H : e.Gen A) :
    e.gen G ≤ e.gen H ↔ G.Below H := by
  simpa using! e.sends G H 1

theorem push_gen (G : e.Gen A) {f : Op B A} (hf : f.Surj) :
    (e.gen G).push f = e.gen (G.push hf) := by
  ext c v
  rw [mem_push]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, mm_assoc ..⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (mm_assoc ..).symm⟩

theorem sum_gen (G : e.Gen A) (H : e.Gen B) :
    (e.gen G).sum (e.gen H) = e.gen (G.plus H) := by
  apply le_antisymm
  · rw [sum_le_push, e.sends, e.sends]
    exact ⟨⟨_, e.law.layers.inl _ _, by simp [Layers.Gen.plus]⟩,
      ⟨_, e.law.layers.inr _ _, by simp [Layers.Gen.plus]⟩⟩
  · rw [le_sum, e.sends, e.sends]
    exact ⟨⟨_, e.law.layers.fst _ _, by simp [Layers.Gen.plus]⟩,
      ⟨_, e.law.layers.snd _ _, by simp [Layers.Gen.plus]⟩⟩

theorem cost_base (f : Op B A) (hf : e.Cost f 0) :
    push f (0 : Program e A) ≤ 0 :=
  (e.sends (e.base A) (e.base B) f).mpr ⟨_, e.law.root_link hf, by simp [Layers.base]⟩

theorem sum_base : (0 : Program e A).sum (0 : Program e B) = 0 :=
  le_antisymm
    ((sum_le_push ..).mpr ⟨e.cost_base _ .inl, e.cost_base _ .inr⟩)
    ((le_sum ..).mpr ⟨e.cost_base _ .fst, e.cost_base _ .snd⟩)

end Env

namespace Env

variable (e)

/-- Key PP witness test. An inclusion on the restriction extends
to the whole generator (and hence to a witness at column level). -/
theorem witness (G : e.Gen C) (H : e.Gen B)
    {i : Op C A} (hi : i.Inj) (f : Op B A) :
    push f (pull i (e.gen G)) ≤ e.gen H ↔
      ∃ g : Op B C, g ◆ i = f ∧ push g (e.gen G) ≤ e.gen H := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := hi
    obtain ⟨s, hs⟩ := G.full
    let L := s ◆ (1 - i ◆ r)
    let M := 1 - L ◆ G.row
    let c : PProbe e := ⟨_, G.lay, G.col, M⟩
    have hm : G.row ◆ M = i ◆ r ◆ G.row := by
      dsimp [M, L]
      rw [mm_sub, mm_one, mm_assoc s, ← mm_assoc, hs, one_mm, sub_mm, one_mm,
        sub_sub_cancel, mm_assoc]
    have hv : r ◆ G.row ∈ pull i (e.gen G) c := by
      rw [mem_pull]
      exact ⟨1, e.law.layers.one _, by simpa [c] using hm⟩
    have v : f ◆ r ◆ G.row ∈ e.gen H c := h c (push_mem f hv)
    obtain ⟨l, hl, he⟩ := v
    change H.row ◆ l ◆ (1 - L ◆ G.row) = f ◆ r ◆ G.row at he
    refine ⟨f ◆ r + H.row ◆ l ◆ L, ?_, (e.sends ..).mpr ⟨l, hl, ?_⟩⟩
    · simp [L, hr]
    · rw [add_mm, mm_assoc f, ← he]; simp
  · rintro ⟨g, rfl, h⟩
    rw [← push_push]
    exact (push_mono _ (push_pull_le _ _)).trans h

end Env

namespace Program

theorem extend_eq (x : Program e A) (f : Op B A) (z : Program e B) :
    x.extend f z = (x.sum z).push (cols f 1) := by simp [extend]

theorem cut_eq (x : Program e A) (f : Op B A) (z : Program e B) :
    x.cut f z = (x.sum z).pull (rows 1 f) := by simp [cut]

@[simp] theorem extend_one (x y : Program e A) : x.extend 1 y = x ⊔ y := by simp [extend]
@[simp] theorem cut_one (x y : Program e A) : x.cut 1 y = x ⊓ y := by simp [cut]

theorem pull_inl {i : Op B A} (hi : i.Inj) :
    ∃ (C : Slot) (u : BasisChange (A + C) B),
      ∀ y : Program e B, y.pull i = (y.push u.mat).pull (inl A C ℂ) := by
  obtain ⟨C, _, u, rfl, -⟩ := hi.splits
  exact ⟨_, u.symm, fun y => by rw [← pull_pull, pull_change]; rfl⟩

variable {a b : Gauge} {x y : Program e A} {z : Program e B}

namespace Atom

theorem gen (G : e.Gen A) : (e.gen G).Atom := ⟨_, rfl⟩

theorem zero : (0 : Program e A).Atom := gen _

theorem push (h : x.Atom) {f : Op B A} (hf : f.Surj) : (x.push f).Atom := by
  obtain ⟨G, rfl⟩ := h
  rw [e.push_gen G hf]
  exact gen _

theorem sum (h : x.Atom) (k : z.Atom) : (x.sum z).Atom := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  rw [e.sum_gen]
  exact gen _

theorem shift (h : x.Atom) (s) : (x.shift s).Atom := h.push (e.lift ..).surj

theorem extend (h : x.Atom) (k : z.Atom) (f : Op B A) : (x.extend f z).Atom := by
  rw [extend_eq]; exact (h.sum k).push ⟨_, cols_inr ..⟩

theorem sup (h : x.Atom) (k : y.Atom) : (x ⊔ y).Atom := by simpa using h.extend k 1

end Atom

namespace PP

theorem fits (h : x.PP a) : e.Fits a A := by
  obtain ⟨_, _, h', -⟩ := h
  exact h'.left

theorem mono (h : x.PP a) (hab : e.GLe a b) : x.PP b := by
  obtain ⟨_, _, hf, rfl⟩ := h
  exact ⟨_, _, hf.mono hab, rfl⟩

theorem pull_gen (G : e.Gen A) (h : e.Fits a A) {i : Op A B} (hi : i.Inj) :
    ((e.gen G).pull i).PP a := by
  obtain ⟨C, u, he⟩ := pull_inl (e:=e) hi
  rw [he, e.push_gen G u.surj]
  exact ⟨_, _, h.change u, rfl⟩

theorem gen (G : e.Gen A) (h : e.Fits a A) : (e.gen G).PP a := by
  simpa using pull_gen G h .one

theorem zero (h : e.Fits a A) : (0 : Program e A).PP a := gen _ h

theorem pull (h : x.PP a) {f : Op A B} (hf : f.Inj) : (x.pull f).PP a := by
  obtain ⟨_, _, hg, rfl⟩ := h
  rw [pull_pull]
  exact pull_gen _ hg (inj_inl.mm hf)

theorem push (h : x.PP a) {f : Op B A} (hf : f.Surj) : (x.push f).PP a := by
  obtain ⟨_, _, hg, rfl⟩ := h
  rw [cross_inl, e.push_gen _ (hf.bidi .one)]
  exact ⟨_, _, hg.surj (hf.bidi .one), rfl⟩

theorem sum (h : x.PP a) (k : z.PP a) : (x.sum z).PP a := by
  obtain ⟨_, _, hg, rfl⟩ := h
  obtain ⟨_, _, hk, rfl⟩ := k
  rw [← pull_bidi, e.sum_gen]
  exact pull_gen _ (hg.add hk) (inj_inl.bidi inj_inl)

theorem shift (h : x.PP a) (s) : (x.shift s).PP a := h.push (e.lift ..).surj

theorem extend (h : x.PP a) (k : z.PP a) (f : Op B A) : (x.extend f z).PP a := by
  rw [extend_eq]; exact (h.sum k).push ⟨_, cols_inr ..⟩

theorem cut (h : x.PP a) (k : z.PP a) (f : Op B A) : (x.cut f z).PP a := by
  rw [cut_eq]; exact (h.sum k).pull ⟨_, fst_rows ..⟩

theorem sup (h : x.PP a) (k : y.PP a) : (x ⊔ y).PP a := by simpa using h.extend k 1
theorem inf (h : x.PP a) (k : y.PP a) : (x ⊓ y).PP a := by simpa using h.cut k 1

end PP

theorem Atom.pp (h : x.Atom) (hf : e.Fits a A) : x.PP a := by
  obtain ⟨_, rfl⟩ := h; exact .gen _ hf

theorem shift_mono (s) : Monotone (shift (m:=e) (A:=A) s) := push_mono _

@[simp] theorem shift_zero (x : Program e A) : x.shift 0 = x := by simp [shift]

theorem shift_add (x : Program e A) (s t) :
    (x.shift t).shift s = x.shift (s + t) := by
  simp only [shift, push_push, Place.lift_add];rfl

theorem shift_pull (x : Program e A) (s) (f : Op A B) :
    (x.pull f).shift s = (x.shift s).pull f := by
  rw [shift, shift, push_change, push_change]
  simp

theorem shift_push (x : Program e A) (s) (f : Op B A) :
    (x.push f).shift s = (x.shift s).push f := by simp [shift]

theorem shift_sum (x : Program e A) (z : Program e B) (s) :
    (x.sum z).shift s = (x.shift s).sum (z.shift s) := by
  simp [sum, shift]

theorem shift_sup (x y : Program e A) (s) :
    (x ⊔ y).shift s = x.shift s ⊔ y.shift s := push_sup ..

theorem shift_inf (x y : Program e A) (s) :
    (x ⊓ y).shift s = x.shift s ⊓ y.shift s := by
  simp only [shift, push_change, pull_inf]

theorem shift_extend (x : Program e A) (z : Program e B) (s) (f : Op B A) :
    (x.extend f z).shift s = (x.shift s).extend f (z.shift s) := by
  rw [extend, extend, shift_sup, shift_push]

theorem shift_cut (x : Program e A) (z : Program e B) (s) (f : Op B A) :
    (x.cut f z).shift s = (x.shift s).cut f (z.shift s) := by
  rw [cut, cut, shift_inf, shift_pull]

theorem scalar_link (L : e.Layer A) {r : ℕ → ℂ} (h : e.Pays (fun i => ‖r i‖) 0) :
    e.Link L L (r • (1 : Op A A)) := by
  have hr : e.Cost (r • (1 : Op 1 1)) 0 := by
    simpa using (Place.Cost.one (A:=1)).smul h
  have ht := e.law.layers.unitL L
  simpa using e.law.layers.mm ht.2 (e.law.layers.mm
    (e.law.layers.kron (e.law.root_link hr) (e.law.layers.one L)) ht.1)

theorem shift_nonpos_gen (G : e.Gen A) {s} (hs : s ≤ 0) :
    (e.gen G).shift s ≤ e.gen G := by
  rw [shift, e.sends]
  exact ⟨_, scalar_link G.lay (Place.Pays.coin.mono hs), by simp⟩

theorem PP.shift_nonpos (h : x.PP a) {s} (hs : s ≤ 0) : x.shift s ≤ x := by
  obtain ⟨_, _, -, rfl⟩ := h
  rw [shift_pull]
  exact pull_mono _ (shift_nonpos_gen _ hs)

theorem PP.mono_shift (h : x.PP a) {s t} (hst : s ≤ t) : x.shift s ≤ x.shift t := by
  simpa [shift_add] using shift_mono t (h.shift_nonpos (sub_nonpos.mpr hst))

end Program
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
