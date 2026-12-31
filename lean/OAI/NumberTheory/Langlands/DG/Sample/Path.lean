module

public import OAI.NumberTheory.Langlands.DG.Sample.Span
public import OAI.NumberTheory.Langlands.DG.Sample.Patch.Works

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


variable {I : Type} {Op : I → I → Type} {k : I} {X : vec.Obj}

inductive Path (Op : I → I → Type) (k : I) (X : vec.Obj) : I → Type
| start (n) (x : X) (hx : Deg n x) : Path Op k X k
| d {i} : Path Op k X i → Path Op k X i
| step {i j} (o : Op i j) : Path Op k X i → Path Op k X j

namespace Path

variable {A : I → T → vec.Obj} (z : ∀ t, Chain X (A k t))
  (eval : ∀ {i j}, Op i j → ∀ t, vec.hom (A i t) (A j t))

def run : {i : I} → Path Op k X i → ∀ t, A i t
  | _,start _ x _,t => z t x
  | _,d p,t => (A _ t).d (run p t)
  | _,step o p,t => act (eval o t) (run p t)

variable (deg : ∀ {i j} (o : Op i j), ∃ n, ∀ t, Deg n (eval o t))
include deg

theorem homog {i} (p : Path Op k X i) : ∃ n, ∀ t, Deg n (run z eval p t) := by
  induction p with
  | start n x hx => exact ⟨n,fun t => by rw [run]; exact (z t).deg hx⟩
  | d _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,fun t => by rw [run]; exact (h t).d⟩
  | step o _ ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := deg o
    exact ⟨m+n,fun t => by rw [run]; exact act_deg.mp (g t) (h t)⟩

theorem patches :
    ∃ (P : ∀ i, Patch (A i)) (g : Chain X (P k).X),
      (∀ t x, (P k).p t (g x) = z t x) ∧
      ∀ {i j} (o : Op i j), ∃ f, (P i).Works (P j) f (eval o) := by
  choose P s using fun i => spans (run z eval (i := i)) (homog z eval deg)
    (fun p => ⟨p.d,fun _ => by rw [run]⟩)
  obtain ⟨g,e⟩ := (P k).source z (by
    intro n x hx
    obtain ⟨y,h⟩ := (s k).has (start n x hx)
    exact ⟨y,fun t => by rw [h,run]⟩)
  refine ⟨P,g,e,?_⟩
  intro i j o
  obtain ⟨n,d⟩ := deg o
  refine (s i).lift (eval o) d (fun p => ?_)
  obtain ⟨y,h⟩ := (s j).has (step o p)
  exact ⟨y,fun t => by rw [h,run]⟩

end Path

end Sample
end OAI.NumberTheory.Langlands.DG
