module

public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
public import OAI.NumberTheory.BSD.Cat.Exact

noncomputable section

namespace OAI.NumberTheory.BSD.Envelope

open Function ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed

variable {G : Stage} {S : AddSeed} {W X Y Z K : S.Obj}

@[expose] public section

variable (F : S.Model G)

structure TightMono (i : X ⟶ₚ Y) : Prop where
  injective : Injective (F.map i)
  lift {Z : S.Obj} (f : Z ⟶ₚ Y) :
    (F.map f).range ≤ (F.map i).range → ∃ g, i ∘ₚ g = f

structure TightEpi (p : X ⟶ₚ Y) : Prop where
  surjective : Surjective (F.map p)
  desc {Z : S.Obj} (f : X ⟶ₚ Z) :
    (F.map p).ker ≤ (F.map f).ker → ∃ g, g ∘ₚ p = f

structure Balance (d : S.Obj → ℝ) : Prop where
  faithful : F.Faithful
  add (X Y : S.Obj) : d (S.prod X Y) = d X + d Y
  le {X Y : S.Obj} (f : X ⟶ₚ Y) (hf : Bijective (F.map f)) : d X ≤ d Y
  iso {X Y : S.Obj} (f : X ⟶ₚ Y) (hf : Bijective (F.map f)) (he : d Y ≤ d X) :
    ∃ g, g ∘ₚ f = S.id X  -- a left inverse suffices
  realize {X Y : S.Obj} (f : X ⟶ₚ Y) :
    ∃ (K Q : S.Obj) (i : K ⟶ₚ X) (p : X ⟶ₚ Q),
      TightMono F i ∧ TightEpi F p ∧
      (F.map i).range = (F.map f).ker ∧ (F.map p).ker = (F.map f).ker ∧
      d K + d Q = d X

end

namespace Balance

variable {F : S.Model G} {d : S.Obj → ℝ} (h : Balance F d)
include h

public theorem mono_of_injective {i : X ⟶ₚ Y} (hi : Injective (F.map i)) :
    S.Mono i := by
  intro Z f g e
  apply h.faithful
  rw [← Hom.cancel_left hi, ← F.map_comp, ← F.map_comp, e]

public theorem epi_of_surjective {p : X ⟶ₚ Y} (hp : Surjective (F.map p)) :
    S.Epi p := by
  intro Z f g e
  apply h.faithful
  rw [← Hom.cancel_right hp, ← F.map_comp, ← F.map_comp, e]

public theorem range_le_ker {i : X ⟶ₚ Y} {f : Y ⟶ₚ Z} :
    (F.map i).range ≤ (F.map f).ker ↔ f ∘ₚ i = 0 := by
  rw [Hom.range_le_ker, ← F.map_comp, ← F.map_zero]
  exact ⟨fun e => h.faithful e, congrArg F.map⟩

public theorem mono_iff (f : X ⟶ₚ Y) : S.Mono f ↔ Injective (F.map f) := by
  refine ⟨fun hf => ?_, h.mono_of_injective⟩
  obtain ⟨K, _, i, _, _, _, hi, _⟩ := h.realize f
  have hz : i = 0 := hf ((h.range_le_ker.mp hi.le).trans (S.comp_zero _).symm)
  rw [← Hom.ker_eq_bot, ← hi, hz, F.map_zero, Hom.range_zero]

public theorem kernel_iff (i : K ⟶ₚ X) (f : X ⟶ₚ Y) :
    S.Kernel i f ↔ TightMono F i ∧ (F.map i).range = (F.map f).ker := by
  constructor
  · intro k
    have hle := h.range_le_ker.mpr k.zero
    refine ⟨⟨(h.mono_iff i).mp k.mono, fun a ha => k.lift a (h.range_le_ker.mp (ha.trans hle))⟩,
      le_antisymm hle ?_⟩
    obtain ⟨_, _, j, _, _, _, hj, _⟩ := h.realize f
    obtain ⟨b, hb⟩ := k.lift j (h.range_le_ker.mp hj.le)
    rw [← hj, ← hb, F.map_comp, Hom.range_comp]
    exact (F.map i).map_le_range _
  · rintro ⟨m, e⟩
    exact ⟨h.mono_of_injective m.injective, h.range_le_ker.mp e.le,
      fun a ha => m.lift a ((h.range_le_ker.mpr ha).trans e.ge)⟩

public theorem exists_kernel (f : X ⟶ₚ Y) :
    ∃ (K : S.Obj) (i : K ⟶ₚ X), S.Kernel i f := by
  obtain ⟨_, _, i, _, hi, _, hi', _⟩ := h.realize f
  exact ⟨_, i, (h.kernel_iff _ _).mpr ⟨hi, hi'⟩⟩

public theorem kernel_le {i : W ⟶ₚ X} {j : K ⟶ₚ X} {f : X ⟶ₚ Y}
    (hi : S.Kernel i f) (hj : S.Kernel j f) : d W ≤ d K := by
  obtain ⟨a, ha⟩ := hj.lift i hi.zero
  obtain ⟨b, hb⟩ := hi.lift j hj.zero
  let e : W ≅ₚ K :=
    ⟨a, b, hj.mono (by rw [← S.assoc, ha, hb, S.comp_id]),
      hi.mono (by rw [← S.assoc, hb, ha, S.comp_id])⟩
  exact h.le a (F.mapIso e).bijective

/-- Tight epi-mono factorization and associated mass formula. -/
public theorem factor {i : K ⟶ₚ X} {f : X ⟶ₚ Y} (hi : S.Kernel i f) :
    ∃ (Q : S.Obj) (p : X ⟶ₚ Q) (m : Q ⟶ₚ Y),
      TightEpi F p ∧ Injective (F.map m) ∧ m ∘ₚ p = f ∧ d K + d Q = d X := by
  obtain ⟨_, Q, j, p, hj, hp, hj', hp', hd⟩ := h.realize f
  have k := (h.kernel_iff _ _).mpr ⟨hj, hj'⟩
  obtain ⟨m, hm⟩ := hp.desc f hp'.le
  rw [← le_antisymm (h.kernel_le hi k) (h.kernel_le k hi)] at hd
  refine ⟨Q, p, m, hp, ?_, hm, hd⟩
  rw [← hm, F.map_comp, Hom.ker_comp] at hp'
  rw [← Hom.ker_eq_bot, ← Hom.map_comap_of_surjective hp.surjective (F.map m).ker, ← hp']
  exact bot_unique (Hom.map_le.mpr fun _ hx => hx)

public theorem bound {i : K ⟶ₚ X} {f : X ⟶ₚ Y} (hi : S.Kernel i f)
    (hf : Surjective (F.map f)) :
    d X ≤ d K + d Y ∧ (d K + d Y ≤ d X ↔ TightEpi F f) := by
  obtain ⟨Q, p, m, hp, hm, he, hd⟩ := h.factor hi
  have hb : Bijective (F.map m) :=
    ⟨hm, fun y => by
      obtain ⟨x, rfl⟩ := hf y
      rw [← he, F.map_comp]
      exact ⟨_, rfl⟩⟩
  have hk : (F.map f).ker = (F.map p).ker := by
    rw [← he, F.map_comp, Hom.ker_comp, Hom.ker_eq_bot.mpr hm, Hom.comap_bot]
  rw [← hd, add_le_add_iff_left, add_le_add_iff_left]
  refine ⟨h.le m hb, ?_, ?_⟩
  · intro hle
    obtain ⟨g, hg⟩ := h.iso m hb hle
    refine ⟨hf, ?_⟩
    intro W a ha
    obtain ⟨b, hba⟩ := hp.desc a (hk.ge.trans ha)
    exact ⟨b ∘ₚ g, by rw [S.assoc, ← he, ← S.assoc g, hg, S.id_comp, hba]⟩
  · intro ht
    obtain ⟨g, hg⟩ := ht.desc p hk.le
    let e : Y ≅ₚ Q := ⟨g, m,
      h.epi_of_surjective hp.surjective (by rw [S.assoc, he, hg, S.id_comp]),
      h.epi_of_surjective hf (by rw [S.assoc, hg, he, S.id_comp])⟩
    exact h.le g (F.mapIso e).bijective

public theorem eq {i : K ⟶ₚ X} {f : X ⟶ₚ Y} (hi : S.Kernel i f) (ht : TightEpi F f) :
    d X = d K + d Y :=
  le_antisymm (h.bound hi ht.surjective).1 ((h.bound hi ht.surjective).2.mpr ht)

/-- Stability by base change. We realize the pullback by a kernel,
which gives one inequality on its mass. Considering the projection to
`W`, this is exactly what is needed to guarantee tightness. -/
public theorem stable {p : X ⟶ₚ Y} (f : W ⟶ₚ Y) (hp : TightEpi F p) :
    ∃ (Z : S.Obj) (g : Z ⟶ₚ X) (q : Z ⟶ₚ W), TightEpi F q ∧ f ∘ₚ q = p ∘ₚ g := by
  let a := S.fst X W
  let b := S.snd X W
  let t := (p ∘ₚ a) - (f ∘ₚ b)
  have te : t ∘ₚ S.inl X W = p := by simp [t, a, b, S.sub_comp, S.assoc]
  have surj : Surjective (F.map t) := by
    intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    rw [← te, F.map_comp]
    exact ⟨_, rfl⟩
  obtain ⟨Z, i, hi⟩ := h.exists_kernel t
  let g := a ∘ₚ i
  let q := b ∘ₚ i
  have comm : p ∘ₚ g = f ∘ₚ q := by
    have hz := hi.zero
    rwa [show t = _ - _ from rfl, S.sub_comp, S.assoc, S.assoc, sub_eq_zero] at hz
  refine ⟨Z, g, q, ?_, comm.symm⟩

  obtain ⟨K, j, hj⟩ := h.exists_kernel p
  obtain ⟨l, hl⟩ := hi.lift (S.inl X W ∘ₚ j) (by rw [← S.assoc, te, hj.zero])
  have gl : g ∘ₚ l = j := by
    rw [show g = S.fst X W ∘ₚ i from rfl, S.assoc, hl, ← S.assoc, S.fst_inl, S.id_comp]
  have ker : S.Kernel l q := by
    have ql : q ∘ₚ l = 0 := by
      rw [show q = S.snd X W ∘ₚ i from rfl, S.assoc, hl, ← S.assoc, S.snd_inl, S.zero_comp]
    refine ⟨?_, ql, ?_⟩
    · intro _ _ _ e
      exact hj.mono (by rw [← gl, S.assoc, e, ← S.assoc g l])
    · intro U v hv
      obtain ⟨w, hw⟩ := hj.lift (g ∘ₚ v) (by rw [← S.assoc, comm, S.assoc, hv, S.comp_zero])
      refine ⟨w, hi.mono (S.prod_ext ?_ ?_)⟩
      · rw [← S.assoc, ← S.assoc (S.fst X W) i v]
        change g ∘ₚ _ = _
        rw [← S.assoc, gl, hw]
      · rw [← S.assoc, ← S.assoc (S.snd X W) i v]
        change q ∘ₚ _ = q ∘ₚ v
        rw [← S.assoc, ql, S.zero_comp, hv]

  have qs : Surjective (F.map q) := by
    intro w
    obtain ⟨x,hx⟩ := hp.surjective (F.map f w)
    obtain ⟨v,hv⟩ := (F.prodIso X W).surjective (x,w)
    have va : F.map a v = x := congrArg Prod.fst hv
    have vb : F.map b v = w := congrArg Prod.snd hv
    have vm : v ∈ (F.map i).range := by
      rw [((h.kernel_iff _ _).mp hi).2, Hom.mem_ker]
      dsimp only [t]
      rw [F.map_sub, F.map_comp, F.map_comp, Hom.sub_apply, Hom.comp_apply, Hom.comp_apply,
        va, vb, hx, sub_self]
    obtain ⟨z,hz⟩ := Hom.mem_range.mp vm
    exact ⟨z, by change F.map (b ∘ₚ i) z = _; rw [F.map_comp, Hom.comp_apply, hz, vb]⟩

  apply (h.bound ker qs).2.mp
  have hb := (h.bound hi surj).1
  rwa [h.add, h.eq hj hp, add_right_comm, add_le_add_iff_right] at hb

@[expose, implicit_reducible] public def regular : S.Regular where
  cover := TightEpi F
  exists_kernel := h.exists_kernel
  exists_factor f := by
    obtain ⟨_, _, hi⟩ := h.exists_kernel f
    obtain ⟨_, p, m, hp, hm, he, -⟩ := h.factor hi
    exact ⟨_, p, m, hp, h.mono_of_injective hm, he⟩
  epi_of_cover hp := h.epi_of_surjective hp.surjective
  desc_of_cover f hi hp he := hp.desc f
    (((h.kernel_iff _ _).mp hi).2.ge.trans (h.range_le_ker.mpr he))
  stable_cover := h.stable
  wt X := (F.obj X).vol
  mono_wt {X Y i} hi := by
    simpa using ((Hom.len_map_of_injective ((h.mono_iff i).mp hi) ⊤).symm.trans_le
      (Cut.len_le_vol _))
  wt_cover hi hp := by
    obtain ⟨t, e⟩ := (h.kernel_iff _ _).mp hi
    exact (Hom.Short.vol ⟨t.injective, e, hp.surjective⟩).symm

/-! ### Testing on a Henkin Envelope -/

variable {C : Stage} (M : h.regular.Envelope C)
include M

public theorem injective_iff_mono (f : X ⟶ₚ Y) :
    Injective (M.map f) ↔ S.Mono f := by
  refine ⟨fun hf _ a b e => ?_, M.mono⟩
  apply M.faithful
  rw [← Hom.cancel_left hf, ← M.map_comp, ← M.map_comp, e]

public theorem injective_iff (f : X ⟶ₚ Y) :
    Injective (M.map f) ↔ Injective (F.map f) :=
  (h.injective_iff_mono M f).trans (h.mono_iff f)

public theorem lexact_iff_kernel (i : K ⟶ₚ X) (f : X ⟶ₚ Y) :
    (M.map i).LExact (M.map f) ↔ S.Kernel i f := by
  refine ⟨fun he => ⟨(h.injective_iff_mono M i).mp he.injective, ?_, ?_⟩,
    fun k => ⟨M.mono k.mono, M.kernel k⟩⟩
  · apply M.faithful
    rw [M.map_comp, he.exact.comp_zero, M.toModel.map_zero]
  · intro _ b hb
    have hle : (M.map b).range ≤ (M.map f).ker := by
      rw [Hom.range_le_ker, ← M.map_comp, hb, M.toModel.map_zero]
    let e := (M.map i).subIso he.injective he.exact.range
    obtain ⟨a, ha⟩ := M.full (e.symm.hom ∘ₒ (M.map b).restrict _ hle)
    refine ⟨a, M.faithful ?_⟩
    rw [M.map_comp, ha]
    exact Hom.ext fun x => congrArg (M.map f).ker.incl (e.apply_symm_apply ((M.map b).restrict _ hle x))

public theorem lexact_iff (i : K ⟶ₚ X) (f : X ⟶ₚ Y) :
    (M.map i).LExact (M.map f) ↔ TightMono F i ∧ (F.map i).range = (F.map f).ker :=
  (h.lexact_iff_kernel M i f).trans (h.kernel_iff i f)

public theorem lexact {i : K ⟶ₚ X} {f : X ⟶ₚ Y} (he : (M.map i).LExact (M.map f)) :
    (F.map i).LExact (F.map f) :=
  let ⟨t, e⟩ := (h.lexact_iff M i f).mp he
  ⟨t.injective, e⟩

private theorem inverse {f : X ⟶ₚ Y} (hf : Bijective (M.map f)) :
    ∃ g, g ∘ₚ f = S.id X ∧ f ∘ₚ g = S.id Y := by
  let e : M.obj X ≅ₒ M.obj Y := ⟨M.map f, hf⟩
  obtain ⟨g, h'⟩ := M.full e.symm.hom
  refine ⟨g, M.faithful ?_, M.faithful ?_⟩
  · rw [M.map_comp, h', M.map_id]
    exact e.symm_hom_comp
  · rw [M.map_comp, h', M.map_id]
    exact e.hom_symm_comp

public theorem surjective_iff (f : X ⟶ₚ Y) :
    Surjective (M.map f) ↔ TightEpi F f := by
  refine ⟨fun hf => ?_, M.surj⟩
  obtain ⟨_, _, hi⟩ := h.exists_kernel f
  obtain ⟨_, p, m, hp, hm, rfl, -⟩ := h.factor hi
  rw [M.map_comp] at hf
  have hm' : Bijective (M.map m) :=
    ⟨(h.injective_iff M m).mpr hm, fun y => let ⟨_, hy⟩ := hf y; ⟨_, hy⟩⟩
  obtain ⟨g, hl, hr⟩ := h.inverse M hm'
  have surj : Surjective (F.map m) :=
    (F.mapIso ⟨m, g, hr, hl⟩).surjective
  refine ⟨by rw [F.map_comp]; exact surj.comp hp.surjective, ?_⟩
  intro _ b hb
  rw [F.map_comp, Hom.ker_comp, Hom.ker_eq_bot.mpr hm, Hom.comap_bot] at hb
  obtain ⟨a, ha⟩ := hp.desc b hb
  exact ⟨a ∘ₚ g, by rw [S.assoc, ← S.assoc g, hl, S.id_comp, ha]⟩

public theorem surjective {f : X ⟶ₚ Y} (hf : Surjective (M.map f)) :
    Surjective (F.map f) :=
  ((h.surjective_iff M f).mp hf).surjective

public theorem d_short {i : K ⟶ₚ X} {p : X ⟶ₚ Y} (hs : (M.map i).Short (M.map p)) :
    d X = d K + d Y :=
  h.eq ((h.lexact_iff_kernel M i p).mp hs.lexact) ((h.surjective_iff M p).mp hs.surjective)

end Balance
end OAI.NumberTheory.BSD.Envelope
