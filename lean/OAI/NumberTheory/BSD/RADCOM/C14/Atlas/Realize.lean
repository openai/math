module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Send

/-! Extending coherent families of chart moves to the atlas. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

theorem std_union {s t} (dj : Disjoint s t) :
    D.std (s ∪ t) = D.std s * D.std t := by
  refine Chart.ext rfl ?_
  simp only [Chart.arr_mul, std, D.union dj, Ob.back_mul, Ob.id_mul]

theorem as_pre {s A e} (he : D.Loc s A e) :
    e = (D.std s).pre e.arr := Chart.ext he.supp (Arr.id_comp he.on.tgt).symm

/-- A move carries a chart to another chart, both on A. -/
def Carries (r : RIso M M) (A : W.C.Ob) (e d : Chart W α) : Prop :=
  ∀ x, x ≤ (W.H A).full → r (D.see e x) = D.see d x

section
variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {r : RIso M M}

theorem Carries.pre (h : D.Carries r A e d) (he : D.Loc s A e)
    (hd : D.Loc t A d) (hu : u :ₒ B.back ⟶ A.back) :
    D.Carries r B (e.pre u) (d.pre u) := by
  intro x _
  rwₒ [he.see_pre, hd.see_pre, h]

theorem Carries.send (h : D.Carries r A e d) (he : D.Loc s A e)
    (hd : D.Loc t A d) {f : W.G.Back.NFlag} (hf : f.host = W.H A) :
    pushF r (D.send e f) = D.send d f := by
  refine cut_ext fun _ => ?_
  rwₒ [r.embed.toPush.cut_pushF, he.cut_send, hd.cut_send, h]

end

theorem realize (root : Finset α) (σ : Finset α → Finset α) (g : Chart W α → Chart W α)
    (loc : ∀ {s A e}, root ⊆ s → D.Loc s A e → D.Loc (σ s) A (g e))
    (pre : ∀ e u, g (e.pre u) = (g e).pre u)
    (mul : ∀ {s t A B e d}, root ⊆ s → D.Loc s A e → D.Loc t B d → Disjoint s t →
      Disjoint (σ s) (σ t) ∧ ∃ d', D.Loc (σ t) B d' ∧ g (e * d) = g e * d')
    (surj : ∀ t, root ⊆ t → ∃ s, root ⊆ s ∧ σ s = t) :
    ∃ r : RIso M M, ∀ {s A e}, root ⊆ s → D.Loc s A e → D.Carries r A e (g e) := by
  let f (s) (x : D.Cell s) := D.see (g (D.std s)) x.val
  have h {s} (hs : root ⊆ s) := loc hs (D.loc_std s)
  obtain ⟨r, hr⟩ := D.hor.auto root f (fun _ hs => (h hs).embed) (by
      intro s t hs hst x
      have dj0 : Disjoint s (t \ s) := Finset.disjoint_sdiff
      obtain ⟨dj, d, hd, eq⟩ := mul hs (D.loc_std s) (D.loc_std (t \ s)) dj0
      rw [← std_union _ dj0, Finset.union_sdiff_of_subset hst] at eq
      change D.see _ (D.up _ _ _).val = _
      rw [D.val_up hst, eq]
      exact (h hs).see_right hd dj x.le) (by
      intro t ht x
      obtain ⟨s, hs, rfl⟩ := surj t ht
      exact ⟨s, hs, (h hs).onto x⟩)
  refine ⟨r, fun {s A e} hs he => ?_⟩
  have std' : D.Carries r (D.box s) (D.std s) (g (D.std s)) := by
    intro x hx
    rw [D.see_std hx, paint, hr s hs]
    dsimp only [f]
    rw [val_nc hx]
  rw [D.as_pre he, pre]
  exact std'.pre (D.loc_std _) (h hs) he.on

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {r r' : RIso M M}

theorem Loc.ext_tensor (he : D.Loc s A e)
    (eq : ∀ {t B d}, D.Loc t B d → Disjoint s t →
      ∀ x, x ≤ (W.H (A * B)).full → r (D.see (e * d) x) = r' (D.see (e * d) x)) :
    r = r' := by
  refine RIso.ext (D.hor.ind s (isClosed_eq r.embed.toPush.continuous
    r'.embed.toPush.continuous) ?_)
  intro t h x
  have hd := D.loc_std (t \ s)
  have h' := he.mul hd Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset h] at h'
  obtain ⟨y, hy⟩ := h'.onto x
  rw [← hy]
  exact eq hd Finset.disjoint_sdiff _ y.le

end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
