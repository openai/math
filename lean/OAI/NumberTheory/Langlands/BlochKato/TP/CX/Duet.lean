module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathLocks

/-!
# Synchronous paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {X X' Y Y' Z Z' : Node R D}
variable {a b c : D}

abbrev Node.duet (X X' : Node R D) : Node R D where
  obj a := (X.obj a).prod (X'.obj a)
  up h := (X.up h).prodMap (X'.up h)
  refl a := by rw [X.refl, X'.refl]; rfl
  trans h k := by rw [← X.trans h k, ← X'.trans h k]; rfl

namespace Path

variable {p : Path X Y} {p' : Path X' Y'} {q : Path Y Z} {q' : Path Y' Z'}
variable {e : p.fee = p'.fee} {f : q.fee = q'.fee}

def zip (p : Path X Y) (p' : Path X' Y') (e : p.fee = p'.fee) :
    Path (X.duet X') (Y.duet Y') where
  fee := p.fee
  map h := (p.map h).prodMap (p'.map (by rwa [← e]))
  pre h k := LinearMap.ext fun x => Prod.ext
    (p.pre_apply h k x.1) (p'.pre_apply h (by rwa [← e]) x.2)
  post h k := LinearMap.ext fun x => Prod.ext
    (p.post_apply h k x.1) (p'.post_apply (by rwa [← e]) k x.2)

@[simp] theorem zip_fee : (zip p p' e).fee = p.fee := rfl

theorem Runs.zip {i j} (h : Runs p a b i) (k : Runs p' a b j) (e : p.fee = p'.fee) :
    Runs (zip p p' e) a b (i.prodMap j) := by
  rw [← h.eqn, ← k.eqn]
  exact ⟨h.le, rfl⟩

theorem zip_seq :
    zip p p' e ≫ₛ zip q q' f = zip (p ≫ₛ q) (p' ≫ₛ q') (congrArg₂ (· + ·) e f) := by
  apply eq_of_tie (p.fee + q.fee) rfl rfl
  intro a b k
  have i := p.runs (le_refl (a+p.fee))
  have i' := p'.runs (show a+p'.fee ≤ a+p.fee by rw [e])
  have j := q.runs (show a+p.fee+q.fee ≤ b by rw [add_assoc, k])
  have j' := q'.runs (show a+p.fee+q'.fee ≤ b by rw [← f, add_assoc, k])
  exact ((i.zip i' e).seq (j.zip j' f)).tie ((i.seq j).zip (i'.seq j') _) rfl

theorem zip_congr {t : Path X Y} {t' : Path X' Y'} {d}
    (h : p = t) (k : p' = t') : zip p p' e = zip t t' d := by
  cases h; cases k; rfl

theorem Lands.zip {x : X.obj a} {x' : X'.obj a} {y : Y.obj b} {y' : Y'.obj b}
    (h : Lands p x y) (k : Lands p' x' y') (e : p.fee = p'.fee) :
    Lands (zip p p' e) (x, x') (y, y') :=
  let ⟨_,i,l⟩ := h
  let ⟨_,j,r⟩ := k
  ⟨_, i.zip j e, Prod.ext l r⟩

variable {x : (X.duet X').obj a} {y : (Y.duet Y').obj b}

private theorem Lands.components (h : Lands (Path.zip p p' e) x y) :
    Lands p x.1 y.1 ∧ Lands p' x.2 y.2 := by
  obtain ⟨u, i⟩ := p.land (show a+p.fee ≤ b from h.le) x.1
  obtain ⟨v, j⟩ := p'.land (show a+p'.fee ≤ b by rw [← e]; exact h.le) x.2
  rw [h.uniq (i.zip j e)]
  exact ⟨i,j⟩

theorem Lands.fst (h : Lands (Path.zip p p' e) x y) : Lands p x.1 y.1 :=
  h.components.1

theorem Lands.snd (h : Lands (Path.zip p p' e) x y) : Lands p' x.2 y.2 :=
  h.components.2

theorem locks_zip {u : Path X X} {u' : Path X' X'} {d} :
    Locks (zip u u' d) x ↔ Locks u x.1 ∧ Locks u' x.2 :=
  ⟨Lands.components, fun h => Lands.zip h.1 h.2 d⟩

end Path
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
