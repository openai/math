module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# Raw sheet

Externalize the element groups and globalize admitted arrows.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

abbrev Amb (_r : Raw O E) := ∀ A, E A

open Classical in
def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

/-- Embed a subgroup at one coordinate. -/
def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

/-- Extract the projected subgroup. -/
def down (A) (U : AddSubgroup r.Amb) : AddSubgroup (E A) := U.map (r.atObj A)

def fiber (A : O) : AddSubgroup r.Amb := r.embed (⊤ : AddSubgroup (E A))

theorem pr_apply (A x) : r.pr A x = r.inj A (r.atObj A x) := rfl

theorem amb_ext {x y : r.Amb} (h : ∀ A, r.atObj A x = r.atObj A y) : x = y := funext h

open Classical in
@[simp] theorem atObj_inj (A x) : r.atObj A (r.inj A x) = x := Pi.single_eq_same A x

open Classical in
theorem atObj_inj_ne (h : A ≠ B) (x) : r.atObj A (r.inj B x) = 0 :=
  Pi.single_eq_of_ne h x

theorem inj_injective (A) : Function.Injective (r.inj A) :=
  Function.LeftInverse.injective (r.atObj_inj A)

@[simp] theorem inj_mem_embed (U : AddSubgroup (E A)) (x) :
    r.inj A x ∈ r.embed U ↔ x ∈ U := by
  simp [embed, AddSubgroup.mem_map, (r.inj_injective A).eq_iff]

theorem inj_mem (A x) : r.inj A x ∈ r.fiber A := ⟨x, trivial, rfl⟩

theorem pr_self (A) {x} (hx : x ∈ r.fiber A) : r.pr A x = x := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj]

theorem pr_ne (e : A ≠ B) {x} (hx : x ∈ r.fiber B) : r.pr A x = 0 := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj_ne _ e, map_zero]

@[simp] theorem down_embed (U : AddSubgroup (E A)) : r.down A (r.embed U) = U := by
  have e : (r.atObj A).comp (r.inj A) = AddMonoidHom.id _ := by ext; simp
  simp [down, embed, AddSubgroup.map_map, e]

theorem down_embed_ne (e : A ≠ B) (U : AddSubgroup (E B)) :
    r.down A (r.embed U) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact r.atObj_inj_ne e x

theorem fiber_zero : r.fiber r.zero = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,rfl⟩
  rw [r.zero_subsingleton.allEq x 0, map_zero]
  rfl

structure Adm (U : AddSubgroup r.Amb) : Prop where
  closed : ∀ A, ∀ x ∈ U, r.pr A x ∈ U
  down_good : ∀ A, r.good (r.down A U)
  small : ∃ s : Finset O, ∀ x ∈ U, ∀ A ∉ s, r.atObj A x = 0

theorem adm_embed {U : AddSubgroup (E A)} (h : r.good U) : r.Adm (r.embed U) where
  closed B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pr_apply]
    by_cases e : B = A
    · subst B
      simpa
    · rw [atObj_inj_ne _ e, map_zero]
      exact AddSubgroup.zero_mem _
  down_good B := by
    by_cases e : B = A
    · subst B
      simpa
    · rw [down_embed_ne _ e]
      exact r.good_bot B
  small := by
    refine ⟨{A},?_⟩
    rintro _ ⟨x,_,rfl⟩ B e
    exact r.atObj_inj_ne (by simpa using e) x

theorem adm_bot : r.Adm ⊥ := by
  simpa [embed] using r.adm_embed (r.good_bot r.zero)

namespace Adm
variable {r} {U V : AddSubgroup r.Amb}

theorem mem_down (h : r.Adm U) (A x) : x ∈ r.down A U ↔ r.inj A x ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.closed A x hx
  · intro hx
    exact ⟨_, hx, r.atObj_inj A x⟩

theorem finite (h : r.Adm U) :
    ∃ s : Finset O, ∀ x ∈ U, ∑ A ∈ s, r.pr A x = x := by
  obtain ⟨s,hs⟩ := h.small
  refine ⟨s, fun x hx => r.amb_ext fun A => ?_⟩
  rw [map_sum, Finset.sum_eq_single A]
  · simp [pr_apply]
  · exact fun _ _ e => r.atObj_inj_ne (Ne.symm e) _
  · intro ha
    exact (r.atObj_inj A _).trans (hs x hx A ha)

theorem down_inf (hu : r.Adm U) (hv : r.Adm V) (A) :
    r.down A (U ⊓ V) = r.down A U ⊓ r.down A V := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,h.1,rfl⟩, ⟨y,h.2,rfl⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨r.inj A x, ⟨(hu.mem_down ..).mp u, (hv.mem_down ..).mp v⟩, r.atObj_inj A x⟩

theorem inf (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  down_good A := by
    rw [hu.down_inf hv]
    exact r.good_inf (hu.down_good A) (hv.down_good A)
  small := by
    obtain ⟨s,hs⟩ := hu.small
    exact ⟨s, fun x hx => hs x hx.1⟩

theorem sup (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊔ V) where
  closed A x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, hu.closed A y hy, _, hv.closed A z hz, (map_add ..).symm⟩
  down_good A := by
    rw [down, AddSubgroup.map_sup]
    exact r.good_sup (hu.down_good A) (hv.down_good A)
  small := by
    classical
    obtain ⟨s,hs⟩ := hu.small
    obtain ⟨t,ht⟩ := hv.small
    refine ⟨s ∪ t, fun x hx A ha => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at ha
    rw [map_add, hs y hy A ha.1, ht z hz A ha.2, add_zero]

end Adm

def block (f : E A →+ E B) : r.Amb →+ r.Amb :=
  (r.inj B).comp (f.comp (r.atObj A))

theorem block_apply (f : E A →+ E B) (x) :
    r.block f x = r.inj B (f (r.atObj A x)) := rfl

theorem block_id (A) : r.block (AddMonoidHom.id (E A)) = r.pr A := rfl

theorem block_zero (A B) : r.block (0 : E A →+ E B) = 0 := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_add (f g : E A →+ E B) : r.block (f + g) = r.block f + r.block g := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_neg (f : E A →+ E B) : r.block (-f) = -r.block f := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_comp (f : E B →+ E C) (g : E A →+ E B) :
    r.block (f.comp g) = (r.block f).comp (r.block g) := by
  apply AddMonoidHom.ext; simp [block_apply]

def entry (A B) (g : r.Amb →+ r.Amb) : E A →+ E B :=
  (r.atObj B).comp (g.comp (r.inj A))

@[simp] theorem entry_block (f : E A →+ E B) : r.entry A B (r.block f) = f := by
  ext; simp [entry, block_apply]

theorem block_entry (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B) :
    r.block (r.entry A B g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (r.pr_self B (ht (r.pr A x))).trans (hs x)

theorem map_block (U) (f : E A →+ E B) :
    AddSubgroup.map (r.block f) U = r.embed ((r.down A U).map f) := by
  rw [embed, down, AddSubgroup.map_map _ f, AddSubgroup.map_map]
  rfl

theorem comap_block {V} (hv : r.Adm V) (f : E A →+ E B) :
    r.fiber A ⊓ V.comap (r.block f) = r.embed ((r.down B V).comap f) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨r.atObj A x, (hv.mem_down ..).mpr hy, r.pr_self A hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨r.inj_mem A x, ?_⟩
    change r.block f (r.inj A x) ∈ V
    rw [block_apply, atObj_inj]
    exact (hv.mem_down ..).mp hx

theorem block_pair (A B) (x y) :
    r.block (r.inl A B) x + r.block (r.inr A B) y =
      r.inj _ (r.pair A B (r.atObj A x, r.atObj B y)) := by
  rw [block_apply, block_apply, ← map_add, inl_add_inr]

theorem block_graph (f : E A →+ E B) :
    (r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp (r.block f)) =
      r.embed (r.graph f) := by
  have e : r.inl A B + (r.inr A B).comp f = r.both (AddMonoidHom.id _) f := by
    ext; simp [both_apply, inl_add_inr]
  rw [← block_comp, ← block_add, e, map_block, fiber, down_embed, graph_eq_map]

def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) where
  carrier := {g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g}
  zero_mem' := ⟨_, r.admits_zero A B, r.block_zero A B⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hf.add hg, r.block_add f g⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, hf.neg, r.block_neg f⟩

theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

/-- The sheet presented by the raw data. -/
def sheet : Sheet where
  Ob := O
  El := r.Amb
  adm := r.Adm
  fiber := r.fiber
  pr := r.pr
  arrows := r.arrows
  zero := r.zero
  plus := r.plus
  fst A B := r.block (r.fst A B)
  snd A B := r.block (r.snd A B)
  inl A B := r.block (r.inl A B)
  inr A B := r.block (r.inr A B)
  adm_bot := r.adm_bot
  adm_inf := Adm.inf
  adm_sup := Adm.sup
  adm_fiber A := r.adm_embed (r.good_top A)
  pr_mem A x := r.inj_mem A _
  pr_self := r.pr_self
  pr_ne e hx := r.pr_ne e hx
  adm_closed := Adm.closed
  adm_finite := Adm.finite
  src_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    simp [block_apply, pr_apply]
  tgt_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    exact r.inj_mem _ _
  adm_map := by
    rintro A B _ U ⟨f,hf,rfl⟩ hu
    rw [map_block]
    exact r.adm_embed (hf.map (hu.down_good A))
  adm_comap := by
    rintro A B _ V ⟨f,hf,rfl⟩ hv
    rw [comap_block _ hv]
    exact r.adm_embed (hf.comap (hv.down_good B))
  id_rule A := ⟨_, r.admits_id A, r.block_id A⟩
  comp_rule := by
    rintro A B C _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hg.comp hf, r.block_comp g f⟩
  fiber_zero := r.fiber_zero
  fst_rule A B := ⟨_, r.admits_wire (r.fst_wire A B), rfl⟩
  snd_rule A B := ⟨_, r.admits_wire (r.snd_wire A B), rfl⟩
  inl_rule A B := ⟨_, r.admits_wire (r.inl_wire A B), rfl⟩
  inr_rule A B := ⟨_, r.admits_wire (r.inr_wire A B), rfl⟩
  fst_pair A B x y := by rw [block_pair, block_apply, atObj_inj, fst_pair]; rfl
  snd_pair A B x y := by rw [block_pair, block_apply, atObj_inj, snd_pair]; rfl
  pair_fst_snd A B z := by
    rw [block_pair]
    simp [block_apply, pr_apply]
  graph_rule := r.graph_rule

end Raw

end OAI.NumberTheory.BSD.RADCOM.Builder
