module
public import OAI.NumberTheory.BSD.C10.Sec.Coherent
import OAI.NumberTheory.BSD.C10.DSL.Decompose
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

namespace OAI.NumberTheory.BSD.C10

noncomputable section
open ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {A B C D : Cfg} {p q r : Pack palette}

@[expose] public section

/-- The permanent exit, at parameter `η` (if out of range
on some group, use full exit there). -/
def Exit.perm (a : ℕ) (p : Pack palette) (η : ℝ) : Exit p where
  ord := (full a p).ord
  aux i := if η ∈ Set.Ioc 0 (p.auxDiag i) then η else p.auxDiag i
  mem i := by
    split
    · assumption
    · exact ⟨p.auxDiag_pos i, le_rfl⟩

theorem Exit.perm_fits (a : ℕ) (p : Pack palette) (η : ℝ) :
    (perm a p η).Fits a := full_fits a p

@[simp] theorem Exit.perm_res (a : ℕ) (i : p.Hom q) (η : ℝ) :
    (perm a q η).res i = perm a p η := by
  apply Exit.ext
  · exact without_expected_type congrArg ord (full_res a i)
  · funext j; simp [perm]

end

namespace Engine

public def kernelSel (e : Engine) (C : Cfg) (i : p.Hom C.toPack) (η : ℝ) : (e.sec C).Cut :=
  (e.exit (C.removeFace i) (.perm e.a p η)).ker

@[expose] public def kernel (e : Engine) (u : C.Hom D) (η : ℝ) : (e.sec D).Cut :=
  e.kernelSel D u.pack η

variable (e : Engine) [e.Coherent]

public theorem kernelSel_eq (f : Face C D p) (η : ℝ) :
    e.kernelSel D f.rest η = (e.exit f (.perm e.a p η)).ker := by
  obtain ⟨g,s⟩ := f.exists_sq_right (D.removeFace _) (Config.Iso.refl D).toHom (show
    f.rest.trans D.id.pack = (D.removeFace f.rest).rest from rfl)
  have h := Coherent.exit_rename (e := e) s.leftIso (.refl _) s (.perm e.a p η)
  rw [Coherent.rename_refl] at h
  ext i : 1
  have h' := congrArg (fun z => (z.fin i).ker) h
  simpa [extproj, kernelSel, Obj.Hom.ker_comp] using h'

public theorem kernel_eq (u : C.Hom D) (f : Face A D C.toPack) (hu : f.rest = u.pack)
    (η : ℝ) : e.kernel u η = (e.exit f (.perm e.a C.toPack η)).ker := by
  rw [kernel, ← hu, kernelSel_eq]

public theorem kernelSel_relabel {j : p.Hom q} (hj : j.Bij) (i : q.Hom C.toPack) (η : ℝ) :
    e.kernelSel C (j.trans i) η = e.kernelSel C i η := by
  let g := C.removeFace i
  let f := g.read j hj
  obtain ⟨u,h⟩ := Coherent.out_reindex (e := e) hj (Exit.perm_res e.a j η)
  change e.kernelSel _ f.rest _ = e.kernelSel _ g.rest _
  rw [kernelSel_eq, kernelSel_eq, ← h (g := g) (f := f) rfl rfl]
  ext k : 1
  simp [extproj, Obj.Hom.ker_comp]

public theorem kernel_relabel (f : A.Hom C) (hf : f.pack.Bij) (u : C.Hom D) (η : ℝ) :
    e.kernel (f.trans u) η = e.kernel u η :=
  e.kernelSel_relabel hf u.pack η

theorem kernel_composite (f : Face A B p) (g : Face B C q) (h : Face A C r)
    (i : p.Hom r) (j : q.Hom r) (hc : f.Composite g h i j) (η : ℝ) :
    e.kernelSel C h.rest η =
      (e.exit g (.perm e.a q η)).comap (e.kernelSel B f.rest η ⊗ₛₓ ⊤) := by
  rw [kernelSel_eq, kernelSel_eq]
  obtain ⟨u,hu⟩ := Coherent.out_split (e := e) hc.partitioned
    (Exit.perm_res e.a i η) (Exit.perm_res e.a j η)
  ext k : 1
  have he := congrArg (fun z => (z.fin k).ker) (hu hc)
  simpa [extproj, Obj.Hom.ker_comp] using he

public theorem kernelSel_left (b : Block A C B) (i : p.Hom A.toPack) (η : ℝ) :
    e.kernelSel C (i.trans b.pack) η =
      (e.split b).hom.comap (e.kernelSel A i η ⊗ₛₓ ⊤) := by
  obtain ⟨D,f,b',s⟩ := (A.removeFace i).exists_blockSquare_left b
  have hf : i.trans b.pack = f.rest := s.rest
  rw [hf, kernelSel_eq, kernelSel]
  ext k : 1
  have he := congrArg (fun z => (z.fin k).ker)
    (Coherent.exit_blockSquare (e := e) s (.perm e.a p η))
  simpa [extproj, Obj.Hom.ker_comp] using he

public theorem kernelSel_right (b : Block A C B) (i : p.Hom B.toPack) (η : ℝ) :
    e.kernelSel C (i.trans b.rest.pack) η =
      (e.split b).hom.comap (⊤ ⊗ₛₓ e.kernelSel B i η) := by
  rw [← b.flip_toHom, kernelSel_left, Coherent.split_flip]
  ext k : 1
  dsimp only [extproj]
  rw [Obj.Iso.trans_hom, Obj.Hom.comp_comap, ← Obj.map_braid_tens, Obj.Hom.comap_map]
  simp

section
open ShaFiniteness.Stage.Obj

variable {N : Stage} {X X' Y Z Z' P : N.Obj}

lemma comapIso_sup (b : X ≅ₒ Y) (U V : Y.Cut) :
    b.hom.comap (U ⊔ V) = b.hom.comap U ⊔ b.hom.comap V := by
  calc
    _ = b.hom.comap (b.hom.map (b.hom.comap U ⊔ b.hom.comap V)) := by
        simp [Hom.map_sup, Hom.map_comap]
    _ = _ := by rw [Hom.comap_map]; simp

variable [N.Tensor] [N.TensorFlat]

lemma drop_left
    (b : Z ≅ₒ X ⊗ₒ Y) (b' : Z' ≅ₒ X' ⊗ₒ Y)
    (f : X ⟶ₒ X' ⊗ₒ P) (g : Z ⟶ₒ Z' ⊗ₒ P)
    (h : b'.hom ⊗ₕ P.id ∘ₒ g = (rightComm _ _ _).hom ∘ₒ f ⊗ₕ Y.id ∘ₒ b.hom)
    (K : Y.Cut) :
    g.comap (b'.hom.comap (⊤ ⊗ₛ K) ⊗ₛ ⊤) =
      b.hom.comap (f.ker.cross K) := by
  have hr : (rightComm X' P Y).hom.comap ((⊤ ⊗ₛ K) ⊗ₛ ⊤) = (⊥ : (X' ⊗ₒ P).Cut).cross K := by
    have hr : (rightComm X' P Y).hom.map (⊤ ⊗ₛ K) = (⊤ ⊗ₛ K) ⊗ₛ ⊤ := by
      simp [rightComm_hom, Hom.comp_map]
    rw [← hr, Hom.comap_map]
    simp
  rw [← Hom.comap_tens_top_of_flat _ _ P.flat, ← Hom.comp_comap, h, Hom.comp_comap, hr,
    Hom.comp_comap, Hom.comap_cross, Hom.comap_bot, Hom.id_comap]

end

public theorem kernelSel_block
    (b : Block A C B) (l : p.Hom A.toPack) (r₀ : q.Hom B.toPack)
    (u : r.Hom C.toPack) {i : p.Hom r} {j : q.Hom r} (h : Pack.Partitioned i j)
    (hl : l.trans b.pack = i.trans u) (hr : r₀.trans b.rest.pack = j.trans u) (η : ℝ) :
    e.kernelSel C u η = (e.split b).hom.comap
      ((e.kernelSel A l η).cross (e.kernelSel B r₀ η)) := by
  obtain ⟨C',f,b',s⟩ := (A.removeFace l).exists_blockSquare_left b
  let g := C'.removeFace (r₀.trans b'.rest.pack)
  have hc := g.composite_join f h.symm
  have hu : (g.join f h.symm).rest = u := by
    apply h.hom_ext
    · rw [← hc.right, ← hl]; exact s.rest.symm
    · rw [← hc.left, ← hr, ← s.cross]
      rfl
  rw [← hu, kernel_composite _ g f _ j i hc]
  dsimp only [g, Config.removeFace]
  rw [kernelSel_right]
  unfold kernelSel
  ext k : 1
  dsimp only [extproj]
  have hs := congrArg (fun z => z.fin k) (Coherent.exit_blockSquare (e := e) s (.perm e.a p η))
  dsimp only [extproj] at hs
  exact drop_left _ _ _ _ hs _

public theorem kernel_partition {C' D' : Cfg}
    (i : C.Hom D) (j : C'.Hom D) (h : Pack.Partitioned i.pack j.pack)
    (u : D.Hom D') (b : Block A D' B)
    (l : C.Hom A) (r : C'.Hom B)
    (hl : l.trans b.toHom = i.trans u) (hr : r.trans b.rest = j.trans u) (η : ℝ) :
    e.kernel u η = e.kernel (i.trans u) η ⊔ e.kernel (j.trans u) η := by
  rw [← hl, ← hr, kernel, kernel, kernel, Config.Hom.trans_pack, Config.Hom.trans_pack,
    kernelSel_left, kernelSel_right, kernelSel_block _ b l.pack r.pack u.pack h
      (congrArg Config.Hom.pack hl) (congrArg Config.Hom.pack hr)]
  ext k : 1
  exact comapIso_sup _ _ _

public theorem kernel_block {C' D' : Cfg}
    (b : Block C D C') (u : D.Hom D') (b' : Block A D' B)
    (l : C.Hom A) (r : C'.Hom B)
    (hl : l.trans b'.toHom = b.toHom.trans u) (hr : r.trans b'.rest = b.rest.trans u)
    (η : ℝ) :
    e.kernel u η = e.kernel (b.toHom.trans u) η ⊔ e.kernel (b.rest.trans u) η :=
  e.kernel_partition _ _ b.partitioned u b' l r hl hr η

end Engine

end
end OAI.NumberTheory.BSD.C10
