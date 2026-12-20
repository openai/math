module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Reindex
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.ConjEndAlg

/-!
# Transport of grids

* `g.post φ` via algebra hom.
* `g.relabel` for equivalent indexing.
* `g.transport` along isomorphism and relabeling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet Sheet.Arr C11EC

variable {C : Sheet} [C.Linear KB] {X : C.Ob} {I Λ : Type}
variable (g : Grid X I Λ)

section Post
variable {D : Sheet} [D.Linear KB] {Y : D.Ob} (φ : X.End →ₐ[KB] Y.End)

def post : Grid Y I Λ where
  B := φ.comp g.B
  σ a := φ (g.σ a)
  σ_zero := by rw [g.σ_zero,map_one]
  σ_add a b := by rw [g.σ_add,map_mul]
  σ_mul_B a f := by rw [AlgHom.comp_apply,AlgHom.comp_apply,← map_mul,← map_mul,g.σ_mul_B]

theorem post_B (f) : (g.post φ).B f = φ (g.B f) := rfl
theorem post_σ (a) : (g.post φ).σ a = φ (g.σ a) := rfl

theorem post_lane : (g.post φ).lane = g.lane.post φ := rfl
theorem post_mask : (g.post φ).mask = g.mask.post φ := rfl

theorem post_zone (f) : (g.post φ).zone f = φ (g.zone f) := rfl
theorem post_color (f) : (g.post φ).color f = φ (g.color f) := rfl

end Post

variable {J M : Type} (e : J ≃ I) (b : Λ ≃ M)

/-- Grid with labels replaced via equivalences; old grid `Reindex` new grid via identity. -/
def relabel : Grid X J M where
  B := g.B.comp (AlgHom.pi fun w => Pi.evalAlgHom _ _ (b w.1, fun i => w.2 (e i)))
  σ a := g.σ (fun i => a (e.symm i))
  σ_zero := g.σ_zero
  σ_add _ _ := g.σ_add _ _
  σ_mul_B a u := by
    change g.σ _ * g.B (fun w => u (b w.1, fun i => w.2 (e i))) =
      g.B (fun w => u (b w.1, (fun i => w.2 (e i)) - a)) * g.σ _
    rw [g.σ_mul_B]
    simp only [Pi.sub_apply,Equiv.symm_apply_apply]
    rfl

theorem relabel_B (u) :
    (g.relabel e b).B u = g.B (fun w => u (b w.1, fun i => w.2 (e i))) := rfl

theorem relabel_σ (a) :
    (g.relabel e b).σ a = g.σ (fun i => a (e.symm i)) := rfl

theorem reindex_relabel : g.Reindex (g.relabel e b) e b X.id where
  on := ⟨rfl,rfl⟩
  iso := by simp
  σ _ := by simp [relabel_σ]
  B _ := by simp [relabel_B]

variable {Y : C.Ob} {f : C.Arr} (t : f :ₒ X ⟶ Y) (hf : f.Iso)

/-- Transport along isomorphism and relabel. -/
def transport : Grid Y J M :=
  (g.relabel e b).post (hf.conjEndAlg KB t).toAlgHom

theorem arr_transport_B (u) :
    ((g.transport e b t hf).B u).arr =
      f ⊚ (g.B (fun w => u (b w.1, fun i => w.2 (e i)))).arr ⊚ f.inv := rfl

theorem arr_transport_σ (a) :
    ((g.transport e b t hf).σ a).arr =
      f ⊚ (g.σ (fun i => a (e.symm i))).arr ⊚ f.inv := rfl

theorem reindex_transport :
    g.Reindex (g.transport e b t hf) e b f.inv where
  on := by wt
  iso := hf.inv
  σ a := by
    rw [arr_transport_σ, ← comp_assoc, hf.inv_comp]
    rwₒ [id_comp]
    simp
  B u := by rwₒ [arr_transport_B, ← comp_assoc f.inv, hf.inv_comp,id_comp]

variable {g e b}

theorem eq_transport {g' : Grid Y J M} (h : g.Reindex g' e b f.inv) :
    g' = g.transport e b t hf := by
  apply Grid.ext
  · intro u
    apply Ob.Hom.ext
    rwₒ [arr_transport_B, h.B, ← comp_assoc, hf.comp_inv, id_comp]
  · intro a
    apply Ob.Hom.ext
    rwₒ [arr_transport_σ, ← h.σ', ← comp_assoc, hf.comp_inv, id_comp]

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
