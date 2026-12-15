module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeElementary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- Ask for P on x and Q on fx. -/
abbrev ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) : Raw L X :=
  { P.prod Q with
    b := fun i => ((P.prod Q).b i).comap fun a => ((a.1,f i a.1),a.2)
    valid := valid_comap (P.prod Q).valid
      (fun i _ _ => Prod.ext (Prod.ext rfl (map_add (f i) _ _)) rfl)
      (fun _ _ _ e => Prod.ext (congrArg (fun a => a.1.1) e) (Prod.mk.inj e).2) }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev tr (P : Raw L X) (I : Sector) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) :
    Raw L Y where
  Y i := X i × (P.prod Q).Y i
  B i := (Env.atom I (X i)).prod ((P.prod Q).B i)
  addB i := (additiveEnv_atom I).prod ((P.prod Q).addB i)
  b i := ((P.prod Q).b i).comap fun a => ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap (P.prod Q).valid
    · intro i a b
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact add_add_add_comm ..
    · rintro i ⟨y,x,z⟩ ⟨y',x',z'⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl,h⟩,rfl⟩ := e
      rw [add_right_cancel h]

end Raw

namespace Probe

def ask (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  mk I (P.rep.ask Q.rep f)

def tr (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L J Y :=
  mk J (P.rep.tr I Q.rep f)

def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  (tap a).ask P f

def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  P.tr Q f

end Probe

def World.send (W : World L) (f : ∀ i, X i →+ Y i) : W.Val X →+ W.Val Y where
  toFun x i w := f i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (f i)
  map_add' _ _ := funext fun i => funext fun _ => map_add (f i) _ _

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
theorem World.Typed.send (hx : W.Typed I x) (f : ∀ i, X i →+ Y i) :
    W.Typed I (W.send f x) :=
  hx.map _

variable [Costs]

namespace World

section
variable {P : Raw L X} {Q : Raw L Y} {f : ∀ i, X i →+ Y i}

theorem has_mk_ask (h : I ≤ J) :
    W.Has (Probe.mk I (P.ask Q f)) x ↔
      W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨z,hz,(free_comap.mp hf).2⟩)
    exact ⟨⟨hx,hp⟩,(hx.mono h).send f,hq⟩
  · rintro ⟨⟨hx,hp⟩,_,hq⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨hx,supplies_iff.mpr ⟨z,hz,free_comap.mpr ⟨hx.1.pair hz.1, hf⟩⟩⟩

theorem has_mk_tr (h : I ≤ J) :
    W.Has (Probe.mk J (P.tr I Q f)) y ↔
      ∃ x, W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (y + W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hy,hs⟩
    obtain ⟨xz,hxz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hx,hz⟩ := local_prod.mp hxz
    have ht := local_atom.mp hx
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨_,hz,(free_comap.mp hf).2⟩)
    exact ⟨_, ⟨ht,hp⟩, hy.add ((ht.mono h).send _), hq⟩
  · rintro ⟨x, ⟨hx,hp⟩, hy, hq⟩
    have ht := hy.sub ((hx.mono h).send f)
    rw [add_sub_cancel_right] at ht
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨ht,supplies_iff.mpr ⟨_, local_prod.mpr ⟨local_atom.mpr hx,hz⟩,
      free_comap.mpr ⟨ht.1.pair (hx.1.pair hz.1),hf⟩⟩⟩

end

variable {P : Probe L I X} {Q : Probe L J Y}

theorem has_ask {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.ask Q f) x ↔ W.Has P x ∧ W.Has Q (W.send f x) := by
  rw [Probe.ask, has_mk_ask h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr_add {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y + W.send f x) := by
  rw [Probe.tr, has_mk_tr h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y - W.send f x) := by
  rw [has_tr_add h]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, sub_neg_eq_add]; exact hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, ← sub_eq_add_neg]; exact hy⟩

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) :=
  has_ask le_rfl

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) :=
  has_tr le_rfl

end World

namespace Probe

open World

theorem mk_ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk I (P.ask Q f) = (mk I P).ask (mk J Q) f :=
  ext fun _ _ => (has_mk_ask h).trans (has_ask h).symm

theorem mk_tr (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk J (P.tr I Q f) = (mk I P).tr (mk J Q) f :=
  ext fun _ _ => (has_mk_tr h).trans (has_tr_add h).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
