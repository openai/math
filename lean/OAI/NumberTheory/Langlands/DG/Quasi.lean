module

public import OAI.NumberTheory.Langlands.DG.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Elementary criteria for acyclicity and quasi-isomorphisms.
-/

namespace Ch

theorem π_eq_zero_iff (A : Ch) (n) (x) :
    A.π n x = 0 ↔ ∃ y, Deg (n-1) y ∧ A.d y = x.1 :=
  Submodule.Quotient.mk_eq_zero _

def Acyclic (A : Ch) : Prop := ∀ n, Subsingleton (A.H n)

theorem subsingleton_iff (A : Ch) (n) :
    Subsingleton (A.H n) ↔
      ∀ x, Deg n x → A.d x = 0 → ∃ y, Deg (n-1) y ∧ A.d y = x := by
  constructor
  · intro h x hx dx
    exact (A.π_eq_zero_iff n ⟨x,hx,dx⟩).mp (Subsingleton.elim ..)
  · intro h
    have z (x : A.H n) : x = 0 := by
      obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
      exact (A.π_eq_zero_iff n x).mpr (h x x.2.1 x.2.2)
    exact ⟨fun a b => (z a).trans (z b).symm⟩

end Ch

namespace Chain

variable {A B : Ch} (f : Chain A B)

theorem map_wt (x) : f (A.wt x) = B.wt (f x) := by
  refine A.ind (fun x => f (A.wt x) = B.wt (f x)) ?_ ?_ x
  · intro _ _ hx; rw [hx,map_smul,f.deg hx]
  · intro _ _ ih jh; rw [map_add,map_add,ih,jh,map_add,map_add]

theorem deg_of (h : Function.Injective f) {x n} (hx : Deg n (f x)) : Deg n x :=
  h (by rw [f.map_wt,hx,map_smul])

/-- Vanishing cone cohomology, in lifting form.
`n` indexes the target; obstruction in source degree `1+n`.
-/
def Fill (n : ℤ) : Prop :=
  ∀ {r s}, Deg (1+n) r → A.d r = 0 → Deg n s → B.d s = f r →
    ∃ u v, Deg n u ∧ Deg (n-1) v ∧ A.d u = r ∧ f u + B.d v = s

theorem fill_of (n : ℤ) (i : Function.Injective (f.homology (1+n)))
    (p : Function.Surjective (f.homology n)) : f.Fill n := by
  intro r s hr dr hs ds
  have z : A.π (1+n) ⟨r,hr,dr⟩ = 0 := by
    apply i
    rw [homology_π,map_zero,B.π_eq_zero_iff]
    exact ⟨s,by rwa [show 1+n-1=n by omega],ds⟩
  obtain ⟨x,hx,dx⟩ := (A.π_eq_zero_iff ..).mp z
  rw [show 1+n-1=n by omega] at hx
  change A.d x = r at dx
  let y : B.cycles n :=
    ⟨s-f x,hs.sub (f.deg hx), by change B.d _ = _; rw [map_sub,ds,f.d,dx,sub_self]⟩
  obtain ⟨t,e⟩ := p (B.π n y)
  obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective _ t
  obtain ⟨v,hv,dv⟩ := (B.π_eq_zero_iff n (y-f.cycles n t)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr e.symm)
  change B.d v = s-f x-f t at dv
  exact ⟨x+t.val,v,hx.add t.2.1,hv,
    by rw [map_add,dx,t.2.2,add_zero], by rw [map_add,dv,sub_sub,add_sub_cancel]⟩

theorem fill_iff (n : ℤ) : f.Fill n ↔
    Function.Injective (f.homology (1+n)) ∧ Function.Surjective (f.homology n) := by
  refine ⟨fun h => ⟨?_,?_⟩, fun ⟨i,p⟩ => f.fill_of _ i p⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x e
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨s,hs,ds⟩ := (B.π_eq_zero_iff _ (f.cycles _ x)).mp e
    rw [show 1+n-1=n by omega] at hs
    obtain ⟨u,_,hu,_,du,_⟩ := h x.2.1 x.2.2 hs ds
    exact (A.π_eq_zero_iff _ x).mpr ⟨u,by rwa [show 1+n-1=n by omega],du⟩
  · intro y
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨u,v,hu,hv,du,dv⟩ := h (Deg.zero ..) (map_zero _) y.2.1 (by rw [y.2.2,map_zero])
    refine ⟨A.π n ⟨u,hu,du⟩, ?_⟩
    rw [homology_π]
    change _ = B.π n y
    rw [eq_comm,← sub_eq_zero,← map_sub,B.π_eq_zero_iff]
    refine ⟨v,hv,?_⟩
    change B.d v = y - f u
    rw [← dv,add_sub_cancel_left]

theorem quasiIso_iff : f.QuasiIso ↔ ∀ n, f.Fill n := by
  refine ⟨fun h n => f.fill_of _ (h _).1 (h _).2,
    fun h n => ⟨?_, ((f.fill_iff n).mp (h n)).2⟩⟩
  rw [show n=1+(n-1) by omega]
  exact ((f.fill_iff _).mp (h _)).1

theorem QuasiIso.fill {f : Chain A B} (h : f.QuasiIso) (n) : f.Fill n :=
  f.quasiIso_iff.mp h n

theorem quasiIso_of_bijective (h : Function.Bijective f) : f.QuasiIso := by
  rw [quasiIso_iff]
  intro n r s _ _ hs ds
  obtain ⟨u,rfl⟩ := h.surjective s
  exact ⟨u,0,f.deg_of h.injective hs,Deg.zero ..,
    h.injective ((f.d u).symm.trans ds), by rw [map_zero,add_zero]⟩

end Chain
end OAI.NumberTheory.Langlands.DG
