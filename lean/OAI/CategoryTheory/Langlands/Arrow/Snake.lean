module

public import OAI.CategoryTheory.Langlands.Arrow

/-!
# Snake lemma

`Arrow.ker_leftExact`, `coker_rightExact`, and `ker_map_δ`, `δ_coker_map` for
the remaining two exactness assertions.
-/

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Arrow

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : Arrow C} {f : Mor X Y} {g : Mor Y Z}

theorem ker_map_monic (hf : f.Monic) : (ker.map f).Monic := by
  intro x y h
  exact inc_monic X (shape.monic_iff.mp hf false (by
    change src.map f (inc X x) = _
    rw [← ker_map_inc_apply, h, ker_map_inc_apply]))

theorem coker_map_epic (hf : f.Epic) : (coker.map f).Epic := by
  rintro y
  obtain ⟨y,rfl⟩ := proj_epic Y y
  have ht : (tgt.map f).Epic := shape.epic_iff.mp hf true
  obtain ⟨x,rfl⟩ := ht y
  exact ⟨proj X x,proj_coker_map_apply ..⟩

theorem ker_leftExact : (ker (C := C)).LeftExact := by
  intro X Y Z f g h hf
  refine ⟨fun y => ?_, ker_map_monic hf⟩
  have hs : ExactA (src.map f) (src.map g) := shape.exact_iff.mp h false
  have ht : (tgt.map f).Monic := shape.monic_iff.mp hf true
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (hs (inc Y y)).mp (by rw [← ker_map_inc_apply, hy, Mor.map_zero])
    obtain ⟨x,rfl⟩ := (exact_inc X x).mp (ht (by rw [← comm_apply, hx]; simp))
    exact ⟨x, inc_monic Y (by rw [ker_map_inc_apply, hx])⟩
  · rintro ⟨x,rfl⟩
    apply inc_monic
    rw [ker_map_inc_apply, ker_map_inc_apply, Mor.map_zero]
    exact (hs _).mpr ⟨_,rfl⟩

theorem coker_rightExact : (coker (C := C)).RightExact := by
  intro X Y Z f g h hg
  refine ⟨fun y => ?_, coker_map_epic hg⟩
  have ht : ExactA (tgt.map f) (tgt.map g) := shape.exact_iff.mp h true
  constructor
  · obtain ⟨y,rfl⟩ := proj_epic Y y
    rw [proj_coker_map_apply, exact_proj]
    rintro ⟨z,hz⟩
    have hs : (src.map g).Epic := shape.epic_iff.mp hg false
    obtain ⟨y',rfl⟩ := hs z
    obtain ⟨x,hx⟩ := (ht (y-d Y y')).mp (by rw [Mor.map_sub, ← comm_apply, hz, sub_self])
    exact ⟨proj X x, by simp [hx]⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := proj_epic X x
    rw [proj_coker_map_apply, proj_coker_map_apply, (ht _).mpr ⟨x,rfl⟩, Mor.map_zero]

open bip


theorem δ_exists (h : ShortExactA f g) :
    ∃ δ : Mor (ker Z) (coker X), ∀ z t, δ z = t ↔
      ∃ y x, src.map g y = inc Z z ∧ d Y y = tgt.map f x ∧ proj X x = t := by
  obtain ⟨hs,ht⟩ := short_iff.mp h
  let S : Sb (bip (src Y) (tgt X)) :=
    ⟨_, IsSb.eq (fst ≫ₐ d Y) (snd ≫ₐ tgt.map f)⟩
  let T := (bip.map (inc Z) (aid (coker X))).pull ((bip.map (src.map g) (proj X)).push S)
  have mem z t : pair z t ∈ T ↔
      ∃ y x, src.map g y = inc Z z ∧ d Y y = tgt.map f x ∧ proj X x = t := by
    constructor
    · rintro ⟨p,(hp : _ = _),e⟩
      rw [Mor.seq_apply, Mor.seq_apply] at hp
      exact ⟨_,_,by simpa using congrArg fst.act e,hp,by simpa using congrArg snd.act e⟩
    · rintro ⟨y,x,hy,hx,rfl⟩
      refine ⟨pair y x, ?_, by simp [hy]⟩
      change (fst ≫ₐ d Y : Mor _ _).act _ = _
      simpa using hx
  have R z : ∃! t, pair z t ∈ T := by
    obtain ⟨y,hy⟩ := hs.epic (inc Z z)
    obtain ⟨x,hx⟩ := (ht.exact (d Y y)).mp (by rw [← comm_apply, hy, inc_d_apply])
    refine ⟨proj X x, (mem ..).mpr ⟨y,x,hy,hx.symm,rfl⟩, fun t et => ?_⟩
    obtain ⟨y',x',hy',hx',rfl⟩ := (mem ..).mp et
    obtain ⟨u,hu⟩ := (hs.exact (y'-y)).mp (by simp [hy,hy'])
    rw [← sub_eq_zero, ← Mor.map_sub, exact_proj]
    exact ⟨u, ht.monic (by rw [← comm_apply, hu]; simp [hx,hx'])⟩
  obtain ⟨δ,hδ⟩ := T.isSb.exists_mor R
  exact ⟨δ, fun z t => ⟨fun e => e ▸ (mem ..).mp (hδ z),
    fun h => (R z).unique (hδ z) ((mem ..).mpr h)⟩⟩

/-- Boundary map in the kernel-cokernel sequence. -/
def δ (h : ShortExactA f g) : Mor (ker Z) (coker X) := (δ_exists h).choose

theorem δ_eq_iff (h : ShortExactA f g) (z t) : (δ h).act z = t ↔
    ∃ y x, src.map g y = inc Z z ∧ d Y y = tgt.map f x ∧ proj X x = t :=
  (δ_exists h).choose_spec z t

theorem ker_map_δ (h : ShortExactA f g) : ExactA (ker.map g) (δ h) := by
  intro z
  rw [δ_eq_iff]
  constructor
  · rintro ⟨y,x,hy,hx,hzero⟩
    obtain ⟨x,rfl⟩ := (exact_proj X x).mp hzero
    obtain ⟨t,ht⟩ := (exact_inc Y (y-src.map f x)).mp (by
      rw [Mor.map_sub, comm_apply, hx, sub_self])
    refine ⟨t, inc_monic Z ?_⟩
    rw [ker_map_inc_apply, ht, Mor.map_sub, ((short_iff.mp h).1.exact _).mpr ⟨x,rfl⟩, sub_zero,hy]
  · rintro ⟨y,rfl⟩
    exact ⟨inc Y y,0,by simp,by simp,by simp⟩

theorem δ_coker_map (h : ShortExactA f g) : ExactA (δ h) (coker.map f) := by
  intro t
  constructor
  · obtain ⟨x,rfl⟩ := proj_epic X t
    rw [proj_coker_map_apply, exact_proj]
    rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := (exact_inc Z (src.map g y)).mp (by
      rw [comm_apply, hy]; exact ((short_iff.mp h).2.exact _).mpr ⟨x,rfl⟩)
    exact ⟨z, (δ_eq_iff ..).mpr ⟨y,x,hz.symm,hy,rfl⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,x,_,hx,rfl⟩ := (δ_eq_iff ..).mp hz
    rw [proj_coker_map_apply, ← hx, d_proj_apply]

theorem δ_natural {X' Y' Z' : Arrow C} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : ShortExactA f g) (h' : ShortExactA f' g')
    (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z')
    (hf : f ≫ₐ b = a ≫ₐ f') (hg : g ≫ₐ c = b ≫ₐ g') :
    δ h ≫ₐ coker.map a = ker.map c ≫ₐ δ h' := by
  symm
  refine Mor.ext fun z => ?_
  obtain ⟨y,x,hy,hx,ht⟩ := (δ_eq_iff h z _).mp rfl
  rw [Mor.seq_apply, Mor.seq_apply, ← ht, proj_coker_map_apply, δ_eq_iff]
  refine ⟨src.map b y, tgt.map a x, ?_, ?_, rfl⟩
  · rw [← Mor.seq_apply, ← AF.map_seq, ← hg, AF.map_seq,
      Mor.seq_apply, hy, ker_map_inc_apply]
  · rw [comm_apply, hx, ← Mor.seq_apply, ← AF.map_seq, hf, AF.map_seq, Mor.seq_apply]

end OAI.CategoryTheory.Langlands.Arrow
