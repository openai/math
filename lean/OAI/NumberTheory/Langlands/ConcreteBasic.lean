module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AbelSb

/-!
# Elementary lemmas on exactness, isomorphisms and elements
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C}

namespace IsoA

@[simp] theorem inv_hom_apply (e : IsoA X Y) (y : El Y) :
    e.hom (e.inv y) = y := by rw [← Mor.seq_apply, e.inv_hom, Mor.aid_apply]

@[simp] theorem hom_inv_apply (e : IsoA X Y) (x : El X) :
    e.inv (e.hom x) = x := by rw [← Mor.seq_apply, e.hom_inv, Mor.aid_apply]

theorem hom_monic (e : IsoA X Y) : e.hom.Monic :=
  fun _ _ h => by simpa using congrArg (e.inv.act ·) h

theorem hom_epic (e : IsoA X Y) : e.hom.Epic := fun y => ⟨e.inv y, by simp⟩

theorem inv_monic (e : IsoA X Y) : e.inv.Monic := e.symm.hom_monic
theorem inv_epic (e : IsoA X Y) : e.inv.Epic := e.symm.hom_epic

end IsoA

namespace Mor

theorem congr {f g : Mor X Y} (h : f = g) (x : El X) : f x = g x := h ▸ rfl

theorem monic_iff {f : Mor X Y} :
    f.Monic ↔ ∀ x, f x = 0 → x = 0 := by
  constructor
  · exact fun h x hx => h (hx.trans f.map_zero.symm)
  · exact fun h x y e => sub_eq_zero.mp (h _ (by simp [e]))

theorem epic_iff {f : Mor X Y} :
    f.Epic ↔ ∀ y, ∃ x, f x = y := .rfl

theorem monic_iff_ker {f : Mor X Y} :
    f.Monic ↔ f.ker = ⊥ := by
  rw [monic_iff, ← le_bot_iff]
  constructor
  · exact fun h x => h x
  · exact fun h x => @h x

theorem epic_iff_range {f : Mor X Y} :
    f.Epic ↔ f.range = ⊤ := by
  rw [← top_le_iff]
  constructor
  · exact fun h y _ => h y
  · exact fun h y => h (Sb.mem_top y)

theorem IsIso.monic {f : Mor X Y} (h : f.IsIso) : f.Monic := h.iso.hom_monic
theorem IsIso.epic {f : Mor X Y} (h : f.IsIso) : f.Epic := h.iso.hom_epic

theorem isIso_iff {f : Mor X Y} : f.IsIso ↔ f.Monic ∧ f.Epic :=
  ⟨fun h => ⟨h.monic, h.epic⟩, fun h => Abel.good.reflects f h⟩

theorem Monic.isIso {f : Mor X Y} (h : f.Monic) (h' : f.Epic) : f.IsIso :=
  isIso_iff.mpr ⟨h, h'⟩

theorem Monic.seq {f : Mor X Y} {g : Mor Y Z} (hf : f.Monic) (hg : g.Monic) :
    (f ≫ₐ g).Monic := fun _ _ h => hf (hg (by simpa using h))

theorem Monic.of_seq {f : Mor X Y} {g : Mor Y Z} (h : (f ≫ₐ g).Monic) :
    f.Monic := fun _ _ e => h (by simp [e])

theorem Epic.seq {f : Mor X Y} {g : Mor Y Z} (hf : f.Epic) (hg : g.Epic) :
    (f ≫ₐ g).Epic := by
  intro z
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, by simp⟩

theorem Epic.of_seq {f : Mor X Y} {g : Mor Y Z} (h : (f ≫ₐ g).Epic) :
    g.Epic := by
  intro z
  obtain ⟨x, rfl⟩ := h z
  exact ⟨f x, by simp⟩

theorem Monic.cancel {g : Mor Y Z} (h : g.Monic) {f f' : Mor X Y} :
    f ≫ₐ g = f' ≫ₐ g ↔ f = f' := by
  constructor
  · exact fun hh => Mor.ext fun x => h (by simpa using Mor.congr hh x)
  · rintro rfl; rfl

theorem Epic.cancel {f : Mor X Y} (h : f.Epic) {g g' : Mor Y Z} :
    f ≫ₐ g = f ≫ₐ g' ↔ g = g' := by
  constructor
  · intro hh
    refine Mor.ext fun y => ?_
    obtain ⟨x,rfl⟩ := h y
    simpa using Mor.congr hh x
  · rintro rfl; rfl

theorem Monic.eq_zero {f : Mor X Y} (h : f.Monic) {x : El X} :
    f x = 0 ↔ x = 0 := ⟨monic_iff.mp h x, by rintro rfl; simp⟩

theorem ker_incl_seq (f : Mor X Y) : f.ker.incl ≫ₐ f = 0 := by
  apply Mor.ext; intro x
  simp only [seq_apply, zero_apply]
  exact f.ker.incl_mem x

theorem seq_range_proj (f : Mor X Y) : f ≫ₐ f.range.proj = 0 := by
  apply Mor.ext; intro x
  simp only [seq_apply, zero_apply, Sb.proj_eq_zero]
  exact ⟨_, rfl⟩

theorem monic_of_cancel {f : Mor X Y}
    (h : ∀ {Z} (a b : Mor Z X), a ≫ₐ f = b ≫ₐ f → a = b) : f.Monic := by
  have hf : f.ker.incl = 0 := h _ _ (by rw [ker_incl_seq, zero_seq])
  rw [monic_iff]
  intro x hx
  obtain ⟨z, rfl⟩ := Sb.mem_iff.mp (show x ∈ f.ker from hx)
  rw [hf, zero_apply]

theorem epic_of_cancel {f : Mor X Y}
    (h : ∀ {Z} (a b : Mor Y Z), f ≫ₐ a = f ≫ₐ b → a = b) : f.Epic := by
  have hf : f.range.proj = 0 := h _ _ (by rw [seq_range_proj, seq_zero])
  intro y
  have : f.range.proj y = 0 := by rw [hf, zero_apply]
  exact Sb.proj_eq_zero.mp this

end Mor

namespace IsZeroA

theorem all_eq_zero (h : IsZeroA X) (x : El X) : x = 0 := by
  have := Mor.congr h x
  simpa using this

theorem iff_elements : IsZeroA X ↔ ∀ x : El X, x = 0 :=
  ⟨fun h => h.all_eq_zero, fun h => Mor.ext fun x => by simp; exact h x⟩

end IsZeroA

instance : Subsingleton (El (0 : C)) :=
  ⟨fun x y => ((IsZeroA.zero C).all_eq_zero x).trans ((IsZeroA.zero C).all_eq_zero y).symm⟩

namespace ExactA

variable {f : Mor X Y} {g : Mor Y Z}

theorem iff_range : ExactA f g ↔ f.range = g.ker := by
  constructor
  · exact fun h => Sb.ext fun x => (h x).symm
  · intro h x
    change x ∈ g.ker ↔ x ∈ f.range
    rw [h]

theorem range (h : ExactA f g) : f.range = g.ker := iff_range.mp h

theorem exists_of_eq_zero (h : ExactA f g) {y} (hy : g y = 0) : ∃ x, f x = y :=
  (h y).mp hy

theorem apply_eq_zero (h : ExactA f g) (x : El X) : g (f x) = 0 :=
  (h _).mpr ⟨x, rfl⟩

theorem seq_eq_zero (h : ExactA f g) : f ≫ₐ g = 0 :=
  Mor.ext fun x => by simp [h.apply_eq_zero]

theorem monic_iff (h : ExactA f g) : g.Monic ↔ f = 0 := by
  constructor
  · exact fun hg => hg.cancel.mp (by rw [h.seq_eq_zero, Mor.zero_seq])
  · intro hf
    rw [Mor.monic_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := h.exists_of_eq_zero hy
    rw [hf, Mor.zero_apply]

theorem epic_iff (h : ExactA f g) : f.Epic ↔ g = 0 := by
  constructor
  · exact fun hf => hf.cancel.mp (by rw [h.seq_eq_zero, Mor.seq_zero])
  · intro hg y
    exact h.exists_of_eq_zero (by rw [hg, Mor.zero_apply])

theorem epi_seq {e : Mor W X} (he : e.Epic) :
    ExactA (e ≫ₐ f) g ↔ ExactA f g := by
  unfold ExactA
  apply forall_congr'
  intro y
  refine iff_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e w, by simp⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := he x
    exact ⟨w, by simp⟩

theorem seq_mono {i : Mor Z W} (hi : i.Monic) :
    ExactA f (g ≫ₐ i) ↔ ExactA f g := by
  simp [ExactA, hi.eq_zero]

end ExactA

theorem Mor.exact_ker (f : Mor X Y) : ExactA f.ker.incl f :=
  ExactA.iff_range.mpr f.ker.range_incl
theorem Mor.exact_range (f : Mor X Y) : ExactA f f.range.proj :=
  ExactA.iff_range.mpr f.range.ker_proj.symm

@[simp] theorem Sb.incl_proj (S : Sb X) : S.incl ≫ₐ S.proj = 0 :=
  S.short.exact.seq_eq_zero

@[simp] theorem Sb.incl_proj_seq (S : Sb X) (h : Mor S.quot Y) :
    S.incl ≫ₐ S.proj ≫ₐ h = 0 := by
  rw [← Mor.seq_assoc, Sb.incl_proj, Mor.zero_seq]

namespace bip

theorem el_ext {p q : El (bip X Y)}
    (h₁ : fst.act p = fst.act q) (h₂ : snd.act p = snd.act q) : p = q := by
  calc
    p = pair (fst.act p) (snd.act p) := (pair_eta _).symm
    _ = q := by rw [h₁,h₂,pair_eta]

@[simp] theorem pair_inj {x x' : El X} {y y' : El Y} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa using congrArg (fun p => fst.act p) h
    · simpa using congrArg (fun p => snd.act p) h
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem pair_eq_zero {x : El X} {y : El Y} :
    pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pair_zero_zero, pair_inj]

theorem add_pair (x x' : El X) (y y' : El Y) :
    pair x y + pair x' y' = pair (x+x') (y+y') := by apply el_ext <;> simp

theorem neg_pair (x : El X) (y : El Y) :
    -pair x y = pair (-x) (-y) := by apply el_ext <;> simp

theorem sub_pair (x x' : El X) (y y' : El Y) :
    pair x y - pair x' y' = pair (x-x') (y-y') := by apply el_ext <;> simp

theorem inl_apply (x : El X) : (inl : Mor X (bip X Y)).act x = pair x 0 := by
  simp [pair]
theorem inr_apply (y : El Y) : (inr : Mor Y (bip X Y)).act y = pair 0 y := by
  simp [pair]
@[simp] theorem map_apply (f : Mor X Y) (g : Mor Z W) (p : El (bip X Z)) :
    map f g p = pair (f (fst.act p)) (g (snd.act p)) := by simp [map]

@[simp] theorem fst_inl_apply (x : El X) :
    fst.act ((inl : Mor X (bip X Y)).act x) = x := by rw [inl_apply, fst_pair]
@[simp] theorem snd_inl_apply (x : El X) :
    snd.act ((inl : Mor X (bip X Y)).act x) = 0 := by rw [inl_apply, snd_pair]
@[simp] theorem fst_inr_apply (y : El Y) :
    fst.act ((inr : Mor Y (bip X Y)).act y) = 0 := by rw [inr_apply, fst_pair]
@[simp] theorem snd_inr_apply (y : El Y) :
    snd.act ((inr : Mor Y (bip X Y)).act y) = y := by rw [inr_apply, snd_pair]

theorem short_inl (X Y : C) : ShortExactA (inl : Mor X (bip X Y)) snd where
  monic := fun x y h => by simpa using congrArg (fun p => fst.act p) h
  exact := by
    intro p
    constructor
    · intro h
      exact ⟨fst.act p, el_ext (by simp) (by simp [h])⟩
    · rintro ⟨x,rfl⟩; simp
  epic := fun y => ⟨pair 0 y, by simp⟩

theorem short_inr (X Y : C) : ShortExactA (inr : Mor Y (bip X Y)) fst where
  monic := fun x y h => by simpa using congrArg (fun p => snd.act p) h
  exact := by
    intro p
    constructor
    · intro h
      exact ⟨snd.act p, el_ext (by simp [h]) (by simp)⟩
    · rintro ⟨y,rfl⟩; simp
  epic := fun x => ⟨pair x 0, by simp⟩

end bip
end OAI.NumberTheory.Langlands
