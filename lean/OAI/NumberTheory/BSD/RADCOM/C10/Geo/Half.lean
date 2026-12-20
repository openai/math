module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Half-unit pins

Explicit floor formula. For pins on distinct anchors, a free
extension of pin geometry is just an embedding preserving pinning
and non-pinning of anchors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Function (Embedding)
open scoped Classical

variable {I I' : Type}

namespace Pins

/-- Half-unit pins on distinct anchors. -/
abbrev half {J : Type} [Fintype J] (f : J ↪ I) : Pins I :=
  ⟨J, (1/2 : ℝ) • (QMat.select f).adj⟩

def Half (P : Pins I) (f : P.J ↪ I) : Prop :=
  P.mat = (1/2 : ℝ) • (QMat.select f).adj

theorem half_mat {J : Type} [Fintype J] (f : J ↪ I) :
    (half f).mat = (1/2 : ℝ) • (QMat.select f).adj := rfl

theorem half_half {J : Type} [Fintype J] (f : J ↪ I) :
    (half f).Half f := rfl

namespace Half

variable {P : Pins I} {f : P.J ↪ I} (h : P.Half f)
include h

theorem mat : P.mat = (1/2 : ℝ) • (QMat.select f).adj := h

theorem mat_apply (i j) :
    P.mat i j = if f j = i then ((1/2 : ℝ) • 1) else 0 := by
  rw [h.mat]
  by_cases hj : f j = i <;> simp [QMat.adj_apply, QMat.select_apply, hj]


variable [Finite I]

theorem map (g : I ↪ I') : (P.map g).Half (f.trans g) := by
  change (QMat.select g).adj * P.mat = _ • (QMat.select (g ∘ f)).adj
  rw [h.mat, ← QMat.select_mul, QMat.adj_mul, QMat.mul_smul]

theorem «repeat» (C : Type) [Fintype C] :
    (P.repeat C).Half ((Embedding.refl C).prodMap f) := by
  unfold Half
  rw [repeat_mat, h.mat, select_prod, QMat.blockDiag_smul, QMat.adj_blockDiag]

private theorem mul : P.base.mat * (1 + (1/3 : ℝ) • (QMat.select f).sq).mat = 1 := by
  rw [base, h.mat]
  hmat [QMat.select_mul_adj f.injective]

theorem floor_eq : P.floor = 1 + (1/3 : ℝ) • (QMat.select f).sq :=
  HMat.ext (QMat.inv_eq_of_mul_eq_one h.mul)

end Half

theorem half_proj_apply {J : Type} [Finite J] (f : J ↪ I) (i i') :
    ((QMat.select f).adj * QMat.select f) i i' =
      if i ∈ Set.range f ∧ i = i' then 1 else 0 := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [PinEmb.push_at, QMat.select_apply]
    simp
  · rw [PinEmb.push_off _ _ _ _ hi]
    simp only [hi, false_and, ↓reduceIte]

namespace Half

variable [Finite I] {P : Pins I} {f : P.J ↪ I} (h : P.Half f)
include h

theorem floor_diag : P.floor = HMat.diag (fun i => if i ∈ Set.range f then 4/3 else 1) := by
  rw [h.floor_eq]
  have hm : (QMat.select f).sq =
      HMat.diag (fun i => if i ∈ Set.range f then 1 else 0) := by
    refine HMat.ext_apply fun i j => ?_
    rw [HMat.mat_sq, half_proj_apply, HMat.mat_diag, QMat.diag_apply]
    split_ifs <;> simp_all
  rw [hm, ← HMat.diag_smul, ← HMat.diag_one, ← HMat.diag_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  split <;> norm_num

theorem base_pos : P.base.PosDef := by
  have hf : P.floor.PosDef := by
    rw [h.floor_diag, HMat.posDef_diag]
    intro i; split <;> norm_num
  have eq : P.floor⁻¹ = P.base := by
    apply HMat.ext
    apply QMat.inv_eq_of_mul_eq_one
    rw [h.floor_eq]
    hmat [h.mul]
  exact eq ▸ hf.inv

theorem legal_iff (X : HMat I) : P.Legal X ↔ (X - P.floor).PosDef := by
  rw [Pins.legal_iff, and_iff_right h.base_pos]

variable {P' : Pins I'} {g : P'.J ↪ I'} (h' : P'.Half g)
include h'

theorem pos_pin (e : PinEmb P P') (j : P.J) :
    g (e.pin j) = e.anc (f j) := by
  have w := e.mat_at (f j) j
  rw [h'.mat_apply, h.mat_apply, ite_eq_left rfl] at w
  by_contra hne
  rw [ite_eq_right hne] at w
  exact smul_ne_zero (by norm_num) one_ne_zero w.symm

theorem ext (e e' : PinEmb P P') (he : e.anc = e'.anc) : e = e' := by
  refine PinEmb.ext he ?_
  ext j
  apply g.injective
  rw [h.pos_pin h', h.pos_pin h', he]

theorem compat (a : I ↪ I') (b : P.J ↪ P'.J) (hpos : ∀ j, g (b j) = a (f j)) :
    P'.mat * (QMat.select b).adj = (QMat.select a).adj * P.mat := by
  rw [h.mat, h'.mat, QMat.smul_mul, QMat.mul_smul, ← QMat.adj_mul, ← QMat.adj_mul,
    QMat.select_mul, QMat.select_mul, show g ∘ b = a ∘ f from funext hpos]

omit h in
theorem free_iff' (e : PinEmb P P') :
    e.Free ↔ ∀ j, g j ∈ Set.range e.anc → j ∈ Set.range e.pin := by
  constructor
  · rintro ⟨R,hR,he⟩ j ⟨i,hi⟩
    have hz : R j (e.anc i) = 0 := by
      rw [← QMat.mul_adj_select_apply, hR]; rfl
    by_contra hn
    have c := congrArg (fun M : QMat P'.J P'.J => M j j) he
    rw [h'.mat, QMat.mul_smul, QMat.smul_apply, QMat.mul_adj_select_apply,
      ← hi, hz, smul_zero, QMat.sub_apply, half_proj_apply] at c
    simp [QMat.one_apply, hn] at c
  · intro h
    let Z := 1 - (QMat.select e.pin).adj * QMat.select e.pin
    have hZ : Z = QMat.diag (fun j => if j ∈ Set.range e.pin then 0 else 1) := by
      unfold Z
      refine QMat.ext fun j k => ?_
      rw [QMat.sub_apply, half_proj_apply, QMat.one_apply, QMat.diag_apply]
      by_cases he : j = k
      · subst k
        by_cases hj : j ∈ Set.range e.pin <;> simp [hj]
      · simp [he]
    refine ⟨(2 : ℝ) • (Z * QMat.select g), ?_, ?_⟩
    · rw [QMat.smul_mul]
      suffices Z * QMat.select g * (QMat.select e.anc).adj = 0 by rw [this, smul_zero]
      refine QMat.ext fun j i => ?_
      rw [QMat.mul_adj_select_apply, hZ, QMat.diag_mul_apply, QMat.select_apply]
      by_cases hj : g j = e.anc i
      · simp [h j ⟨i, hj.symm⟩]
      · simp [hj]
    · change _ = Z
      rw [h'.mat, QMat.smul_mul, QMat.mul_smul, QMat.mul_assoc,
        QMat.select_mul_adj g.injective, QMat.mul_one, smul_smul]
      norm_num

theorem free_iff (e : PinEmb P P') :
    e.Free ↔ ∀ i, (e.anc i ∈ Set.range g ↔ i ∈ Set.range f) := by
  rw [h'.free_iff']
  constructor
  · intro hf i
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨k,rfl⟩ := hf j ⟨i, hj.symm⟩
      rw [h.pos_pin h'] at hj
      exact ⟨k,e.anc.injective hj⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.pin j, h.pos_pin h' e j⟩
  · rintro hf j ⟨i,hi⟩
    obtain ⟨k,rfl⟩ := (hf i).mp ⟨j,hi.symm⟩
    exact ⟨k, g.injective ((h.pos_pin h' e k).trans hi)⟩

theorem exists_free (a : I ↪ I') (ha : ∀ i, a i ∈ Set.range g ↔ i ∈ Set.range f) :
    ∃ e : PinEmb P P', e.anc = a ∧ e.Free := by
  choose b hb using fun j => (ha (f j)).mpr ⟨j,rfl⟩
  have hinj : Function.Injective b := by
    intro i j eq
    apply f.injective
    apply a.injective
    rw [← hb, ← hb, eq]
  exact ⟨⟨a,⟨b,hinj⟩,h.compat h' a _ hb⟩,rfl,(h.free_iff h' _).mpr ha⟩

end Half
end Pins

namespace Geo

variable {D C : Type} {a : D → C} {Ω : Samples} (G : Geo Ω a)

theorem half : G.P.Half G.pos := G.pins

theorem floor_eq : G.floor = G.P.floor := G.half.floor_eq.symm

theorem floor_diag :
    G.floor = HMat.diag (fun i => if i ∈ Set.range G.pos then 4/3 else 1) := by
  rw [floor_eq, G.half.floor_diag]

theorem floor_color : G.floor.mat.Colored G.c G.c := by
  refine ⟨?_, fun _ _ => trivial⟩
  intro i j h
  rw [floor_diag, HMat.mat_diag, QMat.diag_apply] at h
  by_cases hij : i = j
  · rw [hij]
  · exact False.elim (h (ite_eq_right hij))

theorem margin_color : G.margin.mat.Colored G.c G.c :=
  G.X_color.sub G.floor_color

theorem legal_iff (X : HMat G.I) :
    G.P.Legal X ↔ (X - G.floor).PosDef := by
  rw [G.floor_eq, G.half.legal_iff]

theorem margin_pos : G.margin.PosDef :=
  (G.legal_iff _).mp G.legal

theorem free_slot {A : Type} [Fintype A] (a : A) :
    (G.P.slot a).Free := by
  rw [G.half.free_iff (G.half.repeat A)]
  intro i
  constructor
  · rintro ⟨⟨a',j⟩,hj⟩
    exact ⟨j,congrArg Prod.snd hj⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(a,j), rfl⟩


theorem free_repeatEmb {A B : Type} [Fintype A] [Fintype B] (u : A ↪ B) :
    (G.P.repeatEmb u).Free := by
  rw [(G.half.repeat A).free_iff (G.half.repeat B)]
  rintro ⟨a,i⟩
  constructor
  · rintro ⟨⟨b,j⟩,hj⟩
    exact ⟨(a,j), Prod.ext rfl (show G.pos j = i from congrArg Prod.snd hj)⟩
  · rintro ⟨⟨a',j⟩,hj⟩
    exact ⟨(u a,j), Prod.ext rfl (show G.pos j = i from congrArg Prod.snd hj)⟩

variable {G} {H : Geo Ω a}

section Mark
variable (u : G.I ↪ H.I) (hu : ∀ i, u i ∈ Set.range H.pos ↔ i ∈ Set.range G.pos)
include hu

theorem floor_select : H.floor.select u = G.floor := by
  rw [H.floor_diag, G.floor_diag, HMat.select_diag _ u.injective]
  simp only [hu]

theorem margin_select_iff :
    H.margin.select u = G.margin ↔ H.X.select u = G.X := by
  rw [margin, margin, HMat.sub_select, floor_select u hu, sub_left_inj]

theorem exists_ext
    (hc : H.c ∘ u = G.c)
    (hm : H.margin.select u = G.margin)
    (hb : QMat.select u * H.B = G.B)
    (hn : ∀ ω, H.noise ω = (G.noise ω).pull (QMat.select u)) :
    ∃ e : Ext G H, e.pe.anc = u := by
  obtain ⟨pe,rfl,hpe⟩ := G.half.exists_free H.half u hu
  exact ⟨⟨pe,hpe,hc,(margin_select_iff _ hu).mp hm,hb,hn⟩,rfl⟩

end Mark

namespace Ext

variable (e : Ext G H)

theorem pos_pin (j : G.P.J) : H.pos (e.pe.pin j) = e.pe.anc (G.pos j) :=
  G.half.pos_pin H.half e.pe j

theorem marked (i : G.I) : e.pe.anc i ∈ Set.range H.pos ↔ i ∈ Set.range G.pos :=
  (G.half.free_iff H.half e.pe).mp e.free i

theorem ext_anc (e' : Ext G H) (h : e.pe.anc = e'.pe.anc) : e = e' :=
  Ext.ext (G.half.ext H.half _ _ h)

theorem floor_eq : H.floor.select e.pe.anc = G.floor :=
  floor_select e.pe.anc e.marked

theorem margin_eq : H.margin.select e.pe.anc = G.margin :=
  (margin_select_iff _ e.marked).mpr e.X_eq

end Ext

section

variable (G : SiteGeo Ω) [Fintype C] [Fintype D] (a : D ↪ C)

theorem word_marked (i : C × G.I) :
    i ∈ Set.range (G.word a).pos ↔ i.2 ∈ Set.range G.pos := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.2,rfl⟩
  · rintro ⟨j,hj⟩
    exact ⟨(i.1,j), Prod.ext rfl hj⟩

theorem word_floor :
    (G.word a).floor = HMat.blockDiag (fun _ => G.floor) := by
  rw [floor, floor, word_pos, select_prod, HMat.blockDiag_add, HMat.blockDiag_smul,
    HMat.blockDiag_sq, HMat.blockDiag_one]

theorem word_margin :
    (G.word a).margin = HMat.blockDiag (fun _ => G.margin) := by
  rw [margin, margin, word_X, word_floor, HMat.blockDiag_sub]

end
end Geo
end OAI.NumberTheory.BSD.RADCOM.C10
