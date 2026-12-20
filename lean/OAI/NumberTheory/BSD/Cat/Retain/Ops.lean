module

public import OAI.NumberTheory.BSD.Cat.Retain.Basic

/-!
# Operations on interval presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Retain

open Stage Stage.Obj

variable {S : AddSeed} {G : Stage} {M : S.Model G}
variable {a b c : S.Obj} {X Y Z : G.Obj}

variable (R : M.Retain)

def seed (a : S.Obj) : R.Rep a (M.obj a) where
  C := M.obj a
  i := (M.obj a).id
  p := (M.obj a).id
  inj := Function.injective_id
  surj := Function.surjective_id
  ok_dom := by rw [Hom.range, Hom.id_map]; exact R.top a
  ok_null := by rw [Hom.id_map]; exact R.bot a

theorem wire_seed (α : a ⟶ₚ b) : (R.seed a).Wire (R.seed b) (M.map α) :=
  Rep.Wire.of_map _ _ _ α (M.map α) rfl rfl

theorem pull_seed (U : (M.obj a).Cut) : (R.seed a).pull U = U :=
  Hom.id_map U

theorem ok_seed (U : (M.obj a).Cut) : (R.seed a).Ok U ↔ R.ok a U := by
  rw [Rep.Ok, pull_seed]

namespace Rep

variable {R} (x : R.Rep a X) (y : R.Rep b Y)

def reindex (e : a ≅ₚ b) : R.Rep b X where
  C := x.C
  i := M.map e.hom ∘ₒ x.i
  p := x.p
  inj := (M.mapIso e).injective.comp x.inj
  surj := x.surj
  ok_dom := by rw [Hom.range, Hom.comp_map]; exact R.map e.hom x.ok_dom
  ok_null := by rw [Hom.comp_map]; exact R.map e.hom x.ok_null

theorem wire_reindex (e : a ≅ₚ b) : x.Wire (x.reindex e) X.id :=
  Wire.of_map _ _ _ e.hom x.C.id rfl rfl

theorem wire_reindex' (e : a ≅ₚ b) : (x.reindex e).Wire x X.id := by
  apply Wire.of_map _ _ _ e.inv x.C.id _ rfl
  change x.i = (M.map e.inv ∘ₒ M.map e.hom) ∘ₒ x.i
  rw [← M.map_comp, e.inv_hom, M.map_id]
  rfl

theorem ok_reindex (e : a ≅ₚ b) (U : X.Cut) : (x.reindex e).Ok U ↔ x.Ok U := by
  have eq : (x.reindex e).pull U = (M.map e.hom).map (x.pull U) := Hom.comp_map ..
  rw [Ok, eq]
  refine ⟨fun h => ?_, fun h => R.map e.hom h⟩
  have := R.map e.inv h
  rw [← Hom.comp_map, ← M.map_comp, e.inv_hom, M.map_id, Hom.id_map] at this
  exact this

def trans (e : X ≅ₒ Z) : R.Rep a Z where
  C := x.C
  i := x.i
  p := e.hom ∘ₒ x.p
  inj := x.inj
  surj := e.surjective.comp x.surj
  ok_dom := x.ok_dom
  ok_null := by
    rw [Hom.ker, Hom.comp_comap, Hom.comap_bot,
        Hom.ker_eq_bot.mpr e.bijective.injective]
    exact x.ok_null

theorem wire_trans (e : X ≅ₒ Z) : x.Wire (x.trans e) e.hom :=
  Wire.of_map _ _ _ (S.id a) x.C.id (by rw [M.map_id]; rfl) rfl

def cover : R.Rep a x.C where
  C := x.C
  i := x.i
  p := x.C.id
  inj := x.inj
  surj := Function.surjective_id
  ok_dom := x.ok_dom
  ok_null := by change R.ok _ (x.i.map ⊥); rw [Hom.map_bot]; exact R.bot _

theorem wire_i : x.cover.Wire (R.seed a) x.i :=
  Wire.of_map _ _ _ (S.id a) x.i (by rw [M.map_id]; rfl) rfl

theorem wire_p : x.cover.Wire x x.p :=
  Wire.of_map _ _ _ (S.id a) x.C.id (by rw [M.map_id]; rfl) rfl

/-! ## Subquotients -/

def quot (U : X.Cut) (h : x.Ok U) : R.Rep a U.quot where
  C := x.C
  i := x.i
  p := U.proj ∘ₒ x.p
  inj := x.inj
  surj := U.proj_surjective.comp x.surj
  ok_dom := x.ok_dom
  ok_null := by rw [Hom.ker, Hom.comp_comap, Hom.comap_bot, U.ker_proj]; exact h

theorem wire_proj (U : X.Cut) (h : x.Ok U) : x.Wire (x.quot U h) U.proj :=
  Wire.of_map _ _ _ (S.id a) x.C.id (by rw [M.map_id]; rfl) rfl

def sub (U : X.Cut) (h : x.Ok U) : R.Rep a U.sub :=
  let V := x.p.comap U
  let p := x.p.subMap V U (Hom.map_le.mpr (fun _ hv => hv))
  { C := V.sub
    i := x.i ∘ₒ V.incl
    p := p
    inj := x.inj.comp V.incl_injective
    surj := by
      intro u
      obtain ⟨z,hz⟩ := x.surj (U.incl u)
      have hv : z ∈ V := Hom.mem_comap.mpr (hz.symm ▸ U.incl_mem u)
      exact ⟨⟨z,hv⟩, U.incl_injective hz⟩
    ok_dom := by rw [Hom.range, Hom.comp_map, Hom.map_top, V.range_incl]; exact h
    ok_null := by
      have ek : p.ker = V.incl.comap x.p.ker := by
        ext v
        change p v = 0 ↔ _
        exact (show p v = 0 ↔ U.incl (p v) = 0 from U.incl_injective.eq_iff.symm)
      have le : x.p.ker ≤ V := x.p.comap_mono bot_le
      rw [Hom.comp_map, ek, Hom.map_comap, V.range_incl]
      simpa [le] using x.ok_null }

theorem wire_incl (U : X.Cut) (h : x.Ok U) : (x.sub U h).Wire x U.incl :=
  Wire.of_map _ _ _ (S.id a) (x.p.comap U).incl (by rw [M.map_id]; rfl) rfl

/-! ## Binary products -/

def prodInput : x.C ×ₒ y.C ⟶ₒ M.obj (S.prod a b) :=
  (M.prodIso a b).symm.hom ∘ₒ x.i.prodMap y.i

theorem pair_prodInput (d : x.C ×ₒ y.C) :
    M.prodIso a b (x.prodInput y d) = (x.i d.1, y.i d.2) :=
  (M.prodIso a b).apply_symm_apply _

theorem ok_prodInput (U : x.C.Cut) (V : y.C.Cut)
    (hu : R.ok a (x.i.map U)) (hv : R.ok b (y.i.map V)) :
    R.ok (S.prod a b) ((x.prodInput y).map (U.prod V)) := by
  refine Has.ok ((((R.has_mem hu).pull (S.fst a b)).and
    ((R.has_mem hv).pull (S.snd ..))).congr (fun z => ?_))
  rw [Hom.mem_map, Hom.mem_map, Hom.mem_map]
  constructor
  · rintro ⟨⟨s,hs,es⟩,⟨t,ht,et⟩⟩
    refine ⟨(s,t), ⟨hs,ht⟩, (M.prodIso a b).injective ?_⟩
    exact (x.pair_prodInput y _).trans (Prod.ext es et)
  · rintro ⟨d,⟨hs,ht⟩,rfl⟩
    have e := (x.pair_prodInput y d).symm
    exact ⟨⟨_,hs,congrArg Prod.fst e⟩, ⟨_,ht,congrArg Prod.snd e⟩⟩

def prod : R.Rep (S.prod a b) (X ×ₒ Y) where
  C := x.C ×ₒ y.C
  i := x.prodInput y
  p := x.p.prodMap y.p
  inj := by
    intro d e h
    have h' := (x.pair_prodInput y d).symm.trans
      ((congrArg (M.prodIso a b) h).trans (x.pair_prodInput y e))
    exact Prod.ext (x.inj (congrArg Prod.fst h')) (y.inj (congrArg Prod.snd h'))
  surj := by
    rintro ⟨u,v⟩
    obtain ⟨s,rfl⟩ := x.surj u
    obtain ⟨t,rfl⟩ := y.surj v
    exact ⟨(s,t),rfl⟩
  ok_dom := by
    rw [Hom.range, ← Cut.prod_top_top]
    exact x.ok_prodInput y _ _ x.ok_dom y.ok_dom
  ok_null := by
    have e : (x.p.prodMap y.p).ker = x.p.ker.prod y.p.ker :=
      Cut.ext fun _ => Prod.ext_iff
    rw [e]
    exact x.ok_prodInput y _ _ x.ok_null y.ok_null

theorem wire_fst : (x.prod y).Wire x (X.fst Y) :=
  Wire.of_map _ _ _ (S.fst ..) (x.C.fst y.C)
    (Hom.ext fun d => congrArg Prod.fst (x.pair_prodInput y d).symm) rfl
theorem wire_snd : (x.prod y).Wire y (X.snd Y) :=
  Wire.of_map _ _ _ (S.snd ..) (x.C.snd y.C)
    (Hom.ext fun d => congrArg Prod.snd (x.pair_prodInput y d).symm) rfl

theorem wire_inl : x.Wire (x.prod y) (X.inl Y) := by
  apply Wire.of_map _ _ _ (S.inl ..) (x.C.inl y.C)
  · apply Hom.ext
    intro d
    change (M.prodIso a b).symm (x.i d, y.i 0) = M.map (S.inl ..) (x.i d)
    simp [prodIso_symm_apply]
  · exact Hom.ext fun _ => Prod.ext rfl (_root_.map_zero y.p).symm

theorem wire_inr : y.Wire (x.prod y) (X.inr Y) := by
  apply Wire.of_map _ _ _ (S.inr ..) (x.C.inr y.C)
  · apply Hom.ext
    intro d
    change (M.prodIso a b).symm (x.i 0, y.i d) = M.map (S.inr ..) (y.i d)
    simp [prodIso_symm_apply]
  · exact Hom.ext fun _ => Prod.ext (_root_.map_zero x.p).symm rfl

/-! ## Finite products -/

theorem wire_back (e : Z ≅ₒ X) : (x.trans e.symm).Wire x e.hom := by
  apply Wire.of_map (x.trans e.symm) x e.hom (S.id a) x.C.id
  · rw [M.map_id]; rfl
  · exact Hom.ext fun _ => e.apply_symm_apply _

theorem exists_pi_fin {n : ℕ} {a : Fin n → S.Obj} {X : Fin n → G.Obj}
    (x : ∀ i, R.Rep (a i) (X i)) :
    ∃ b, ∃ z : R.Rep b (G.pi X), ∀ i, z.Wire (x i) (eval X i) := by
  induction n with
  | zero =>
    let b := Classical.choice S.nonempty
    let z : R.Rep b (G.pi X) :=
      { C := M.obj b
        i := (M.obj b).id
        p := 0
        inj := Function.injective_id
        surj := fun _ => ⟨0, funext fun i => Fin.elim0 i⟩
        ok_dom := (R.seed b).ok_dom
        ok_null := by
          have e : (0 : M.obj b ⟶ₒ G.pi X).ker = ⊤ := by ext; simp
          rw [e, Hom.id_map]
          exact R.top _ }
    exact ⟨b,z,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,y,h⟩ := ih (fun i => x i.succ)
    let z := (x 0).prod y
    let e : G.pi X ≅ₒ X 0 ×ₒ G.pi (fun i : Fin n => X i.succ) :=
      ⟨(eval X 0).prod (Hom.pi fun i => eval X i.succ),
        (Fin.consEquiv (fun i => (X i).α)).symm.bijective⟩
    refine ⟨_,z.trans e.symm, fun i => ?_⟩
    have hz := z.wire_back e
    cases i using Fin.cases with
    | zero => exact ((x 0).wire_fst y).comp hz
    | succ i => exact (h i).comp (((x 0).wire_snd y).comp hz)

theorem exists_pi {ι : Type} [Finite ι] {a : ι → S.Obj} {X : ι → G.Obj}
    (x : ∀ i, R.Rep (a i) (X i)) :
    ∃ b, ∃ z : R.Rep b (G.pi X), ∀ i, z.Wire (x i) (eval X i) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨b,y,h⟩ := exists_pi_fin (fun i => x (e.symm i))
  let f : G.pi X ≅ₒ G.pi (fun i => X (e.symm i)) :=
    ⟨Hom.pi (fun i => eval X (e.symm i)), (e.piCongrLeft' (fun i => (X i).α)).bijective⟩
  refine ⟨_,y.trans f.symm, fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  exact (h j).comp (y.wire_back f)

end Rep
end OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Retain
