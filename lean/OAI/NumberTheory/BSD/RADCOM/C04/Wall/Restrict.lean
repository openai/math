module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Typed
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular

/-! # Restricting wall laws to subdomains -/

public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {D E : WallDom}

variable {T : Tower} {C : Sheet} {J : Type}
variable {P Q : HMat ℕ → Prop}

namespace WallRep

variable {W W' : WallRep C J} {f : HMat ℕ → C.Arr}

theorem Laws.restrict (L : W.Laws E) (h : D ≤ E) : W.Laws D where
  on hv hp := L.on (h.valid hv) (h.step hp)
  zero hv hp := L.zero (h.valid hv) (h.step hp)
  add hv hp hq := L.add (h.valid hv) (h.step hp) (h.step hq)
  comm hv hp hq := L.comm (h.valid hv) (h.step hp) (h.step hq)

theorem Hom.restrict (L : W.Hom E W' f) (h : D ≤ E) : W.Hom D W' f where
  on hv := L.on (h.valid hv)
  comm hv hp := L.comm (h.valid hv) (h.step hp)

theorem Iso.restrict (L : W.Iso E W' f) (h : D ≤ E) : W.Iso D W' f where
  toHom := L.toHom.restrict h
  iso hv := L.iso (h.valid hv)

theorem Agree.restrict (L : W.Agree E W') (h : D ≤ E) : W.Agree D W' where
  X hv := L.X (h.valid hv)
  d hv hp := L.d (h.valid hv) (h.step hp)

theorem Cover.restrict (L : W.Cover E) (h : D ≤ E) : W.Cover D :=
  fun _ _ _ hv hp hq => L (h.valid hv) (h.step hp) (h.step hq)

theorem Lex.restrict (L : W.Lex E) (h : D ≤ E) : W.Lex D :=
  fun _ _ _ hv hp hq => L (h.valid hv) (h.step hp) (h.step hq)

variable {m : MarkMap T C}

theorem MarkLaws.restrict (L : W.MarkLaws (T := T) E Q m) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    W.MarkLaws (T := T) D P m where
  on hv hp := L.on (h.valid hv) (g hp)
  one hv := L.one (h.valid hv)
  add hv hp := L.add (h.valid hv) (g hp)
  mul hv hp hq := L.mul (h.valid hv) (g hp) (g hq)
  comm hv hp hu hq := L.comm (h.valid hv) (g hp) hu (h.step hq)

theorem MarkLinear.restrict [C.Linear KB] (L : W.MarkLinear (T := T) E m) (h : D ≤ E) :
    W.MarkLinear (T := T) D m :=
  fun _ hv => L (h.valid hv)

theorem MarkCover.restrict (L : W.MarkCover (T := T) E Q m) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    W.MarkCover (T := T) D P m :=
  fun _ _ _ _ hv hp => L (h.valid hv) (g hp)

end WallRep

namespace MarkMap

variable {m m' : MarkMap T C}

theorem Lex.restrict (L : Lex (T := T) m E Q) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    Lex (T := T) m D P :=
  fun _ _ _ _ hv hp => L (h.valid hv) (g hp)

theorem Agree.restrict (L : Agree (T := T) m E Q m') (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    Agree (T := T) m D P m' :=
  fun _ _ _ hv hp => L (h.valid hv) (g hp)

theorem Intertwine.restrict {f : HMat ℕ → C.Arr} (L : Intertwine (T := T) m E Q m' f)
    (h : D ≤ E) (g : ∀ ⦃H⦄, P H → Q H) :
    Intertwine (T := T) m D P m' f :=
  fun _ _ _ hv hp => L (h.valid hv) (g hp)

end MarkMap

namespace WallRep

variable {W W' : WallRep C J} {f : HMat ℕ → C.Arr} {m : MarkMap T C}

theorem Typed.restrict (L : W.Typed E) (h : D ≤ E) : W.Typed D where
  on hv hp := L.on (h.valid hv) (h.step hp)

theorem MarkTyped.restrict (L : W.MarkTyped (T := T) E Q m) (h : D ≤ E)
    (g : ∀ ⦃H⦄, P H → Q H) :
    W.MarkTyped (T := T) D P m where
  on hv hp := L.on (h.valid hv) (g hp)

variable {ℓ : C.LocLen} {A : HMat ℕ} {v : QRow ℕ}

theorem IsLocal.restrict (L : W.IsLocal E ℓ) (h : D ≤ E) : W.IsLocal D ℓ :=
  fun _ hv => L (h.valid hv)

theorem GrowsAt.restrict (L : W.GrowsAt E ℓ A v) (h : D ≤ E) : W.GrowsAt D ℓ A v :=
  let ⟨a,c,hc,g⟩ := L
  ⟨a,c,hc,fun _ ht => g _ (h.scalar ht)⟩

theorem Grows.restrict (L : W.Grows E ℓ v) (h : D ≤ E) : W.Grows D ℓ v :=
  fun _ hv => (L (h.valid hv)).restrict h

theorem ConstantAt.restrict (L : W.ConstantAt E ℓ A v) (h : D ≤ E) :
    W.ConstantAt D ℓ A v :=
  fun _ ht => L _ (h.scalar ht)

theorem Regular.restrict (L : W.Regular E ℓ) (h : D ≤ E) : W.Regular D ℓ where
  isLocal := L.isLocal.restrict h
  shape hv hr := (L.shape (h.valid hv) (h.ray hr)).imp (·.restrict h) (·.restrict h)

variable {p : Wall J}

theorem Inverts.restrict (L : W.Inverts E p) (h : D ≤ E) : W.Inverts D p :=
  fun _ hv => L (h.valid hv)

theorem Kills.restrict (L : W.Kills E p) (h : D ≤ E) : W.Kills D p where
  zero hv := L.zero (h.valid hv)
  alt hq ha := (L.alt (h.step hq) ha).restrict h

theorem Freeze.restrict (L : W.Freeze E p W' f) (h : D ≤ E) :
    W.Freeze D p W' f where
  toHom := L.toHom.restrict h
  kills := L.kills.restrict h
  ker hv := L.ker (h.valid hv)
  epi hv := L.epi (h.valid hv)

theorem Stabilize.restrict (L : W.Stabilize E p W' f) (h : D ≤ E) :
    W.Stabilize D p W' f where
  toHom := L.toHom.restrict h
  inverts := L.inverts.restrict h
  iso hv := L.iso (h.valid hv)

end WallRep

end OAI.NumberTheory.BSD.RADCOM
