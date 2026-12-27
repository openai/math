module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Reading
public import Mathlib.CategoryTheory.Idempotents.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig
open _root_.CategoryTheory CategoryTheory Limits

variable {C K : Type*} [Category* C] [Category* K]
    {s : K ⥤ C} {P P' W W' : C}
    {w : Rig s W} {w' : Rig s W'}
    {f : P ⟶ W} {g : W ⟶ P'} {f' : P' ⟶ W'}

section split

lemma of_projector [IsIdempotentComplete K] [s.Faithful]
    {k : W ⟶ P} (h : w.Lift w (k ≫ f)) (e : f ≫ k = 𝟙 P) :
    ∃ p : Rig s P, p.LSM w f := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨x,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split _ q
    (w.ap_injective w <| by rw [ap_comp w w w,hq,Category.assoc,reassoc_of% e])
  have z : w.iso.inv ≫ s.map r ≫ s.map i ≫ w.iso.hom = k ≫ f := by
    rw [← s.map_comp_assoc, ri]; exact hq
  have h₁ : (s.map i ≫ w.iso.hom ≫ k) ≫ f = s.map i ≫ w.iso.hom := by
    rw [Category.assoc, Category.assoc, ← z,w.iso.hom_inv_id_assoc,
      ← s.map_comp_assoc,ir,s.map_id,Category.id_comp]
  have h₂ : f ≫ w.iso.inv ≫ s.map r ≫ s.map i ≫ w.iso.hom = f := by
    rw [z, reassoc_of% e]
  let iso : s.obj x ≅ P :=
    { hom := s.map i ≫ w.iso.hom ≫ k
      inv := f ≫ w.iso.inv ≫ s.map r
      hom_inv_id := by
        rw [← Category.assoc,h₁,Category.assoc,w.iso.hom_inv_id_assoc,← s.map_comp,ir,s.map_id]
      inv_hom_id := by simpa [e] using congrArg (· ≫ k) h₂ }
  have : IsSplitMono i := IsSplitMono.mk' ⟨r,ir⟩
  refine ⟨⟨x,iso⟩,?_⟩
  rw [show f = ap ⟨x,iso⟩ w i from ((ap_eq_iff ..).2 h₁.symm).symm]
  exact lsm_ap ..

end split


/-- Lift a division through f. Use when a modified b' has the property
that its image by g comes from a (unique) preimage `k` in P. -/
lemma divide
    (t : w.Lift w' (g ≫ f')) {j} (hj : w.LSM w' j)
    (nat : (f ≫ g) ≫ f' = f ≫ j)
    {X} {x : Rig s X} {b'} (hb : x.Lift w b')
    (k : X ⟶ P) (hk : k ≫ f ≫ g = b' ≫ g) :
    x.Lift w (k ≫ f) :=
  hj.lift_of_comp ((hb.comp t).congr (by rw [Category.assoc, ← nat, ← Category.assoc k, hk,
    Category.assoc]))

variable [Abelian C]

lemma project
    [IsIdempotentComplete K] [s.Faithful] [Preadditive K] [s.Additive]
    {A B R : C} {a : Rig s A} {b : Rig s B}
    (t : w.Lift w' (g ≫ f')) {j} (hj : w.LSM w' j)
    (nat : (f ≫ g) ≫ f' = f ≫ j)
    -- H-markers A of P, B of W
    {ra : P ⟶ A} {rb : W ⟶ B} {read : P' ⟶ R}
    (tail : w.Reads a f ra)
    (surj : w.LSE b rb)
    {F} (hf : a.Lift b F)
    (ef : ra ≫ F = f ≫ rb)
    (G : B ⟶ R)
    (eg : rb ≫ G = g ≫ read)
    (zero : F ≫ G = 0)
    (ses : IsSES (f ≫ g) read) :
    ∃ p : Rig s P, p.LSM w f := by
  obtain ⟨l,hl,fl⟩ := tail
  obtain ⟨sect,hs,sr⟩ := surj.exists_sec
  let bp := 𝟙 W + (l ≫ F - rb) ≫ sect
  have hb : w.Lift w bp := w.lift_id.add (((hl.comp hf).sub surj.lift).comp hs)
  have fb : f ≫ bp = f := by
    unfold bp
    rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc,
      Preadditive.comp_sub, ← Category.assoc, fl, ef, sub_self, zero_comp, add_zero]
  have br : bp ≫ rb = l ≫ F := by
    simp [bp, Preadditive.add_comp, sr]
  have z : (bp ≫ g) ≫ read = 0 := by
    rw [Category.assoc, ← eg, reassoc_of% br, zero, comp_zero]
  let k := ses.lift _ z
  have hk : k ≫ f ≫ g = bp ≫ g := ses.lift_f _ _
  refine of_projector (divide t hj nat hb k hk) ?_
  have := ses.mono
  rw [← cancel_mono (f ≫ g),Category.id_comp,Category.assoc,hk,reassoc_of% fb]

lemma read_split
    {p : Rig s P} (lsm : p.LSM w f)
    (t : w.Lift w' (g ≫ f')) {j} (hj : w.LSM w' j)
    (nat : (f ≫ g) ≫ f' = f ≫ j)
    {A A' B C' R : C} {a : Rig s A} {a' : Rig s A'} {b : Rig s B}
    {ra} (hr : p.Lift a ra) -- L_t
    {pr} (epi : a'.LSE a pr) -- subdiv from L_(t+H)
    {rb} (surj : w.LSE b rb) -- W read (t+H)
    {F} (hf : a'.Lift b F)
    {rc : P' ⟶ C'} (G : B ⟶ C') (eg : rb ≫ G = g ≫ rc)
    (u : A ⟶ C') (mono : Mono u)
    (tail : ra ≫ u = (f ≫ g) ≫ rc)
    (shift : F ≫ G = pr ≫ u)
    (v : C' ⟶ R) (z : u ≫ v = 0)
    (ses : IsSES (f ≫ g) (rc ≫ v)) :
    p.LSE a ra := by
  obtain ⟨i,hi,ip⟩ := epi.exists_sec
  obtain ⟨sect,hs,sr⟩ := surj.exists_sec
  let b0 := i ≫ F ≫ sect
  have hb : a.Lift w b0 := hi.comp (hf.comp hs)
  have recEq : (b0 ≫ g) ≫ rc = u := by
    rw [Category.assoc, ← eg]
    simp [b0, reassoc_of% sr, shift, reassoc_of% ip]
  have zero : (b0 ≫ g) ≫ rc ≫ v = 0 := by rw [← Category.assoc, recEq, z]
  let k := ses.lift _ zero
  have hk : k ≫ f ≫ g = b0 ≫ g := ses.lift_f _ _
  refine ⟨hr,k,lsm.lift_of_comp (divide t hj nat hb k hk), ?_⟩
  rw [← cancel_mono u,Category.id_comp,Category.assoc,tail,← Category.assoc,hk,recEq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig
