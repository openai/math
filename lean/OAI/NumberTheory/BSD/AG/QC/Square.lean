module
public import OAI.NumberTheory.BSD.AG.QC.Cloud

/-!
# Pulling and pushing maps

The canonical maps are useful when restricting diagrams to smaller
opens, and for base change in cartesian squares.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

variable {X Y X' Y' : Space}
variable {M : Sh X} {N : Sh Y} {M' : Sh X'} {N' : Sh Y'}
variable {f : Hom Y X} {a : Hom X' X} {b : Hom Y' Y}

namespace Map

/-- Transport a map along pullback in a commutative square. -/
def IsPull.square {p : Map a M M'} (hp : p.IsPull) (φ : Map f M N)
    (q : Map b N N') (g : Hom Y' X') (e : f.comp b = a.comp g) :
    Map g M' N' :=
  hp.desc g ((q.comp φ).cast e)

theorem IsPull.square_act {p : Map a M M'} (hp : p.IsPull) (φ : Map f M N)
    (q : Map b N N') (g : Hom Y' X') (e : f.comp b = a.comp g) (s) :
    (hp.square φ q g e).act (p.act s) = q.act (φ.act s) := by
  rw [← comp_act, IsPull.square, IsPull.desc_comp, cast_act, comp_act]

theorem IsPull.square_isPull {p : Map a M M'} (hp : p.IsPull) {φ : Map f M N}
    (hφ : φ.IsPull) {q : Map b N N'} (hq : q.IsPull)
    (g : Hom Y' X') (e : f.comp b = a.comp g) :
    (hp.square φ q g e).IsPull :=
  (hp.comp_iff _).mp <| (hq.comp hφ).congr e fun s => (hp.square_act φ q g e s).symm

def pullSq (φ : Map f M N) (a : Hom X' X) (b : Hom Y' Y)
    (g : Hom Y' X') (e : f.comp b = a.comp g) :
    Map g (M.pull a) (N.pull b) :=
  (M.isPull a).square φ (N.toPull b) g e

theorem pullSq_act (φ : Map f M N) (a : Hom X' X) (b : Hom Y' Y)
    (g : Hom Y' X') (e : f.comp b = a.comp g) (s) :
    (φ.pullSq a b g e).act ((M.toPull a).act s) = (N.toPull b).act (φ.act s) :=
  (M.isPull a).square_act _ _ _ _ _

theorem IsPull.pullSq {φ : Map f M N} (hφ : φ.IsPull)
    (a : Hom X' X) (b : Hom Y' Y) (g : Hom Y' X') (e : f.comp b = a.comp g) :
    (φ.pullSq a b g e).IsPull :=
  (M.isPull a).square_isPull hφ (N.isPull b) g e

/-- Transport a map along pushforward in a commutative square. -/
def IsPush.square {q : Map b N N'} (hq : q.IsPush)
    {g : Hom Y' X'} (φ : Map g M' N') (p : Map a M M')
    (f : Hom Y X) (e : a.comp g = f.comp b) : Map f M N :=
  hq.lift f ((φ.comp p).cast e)

theorem IsPush.square_act {q : Map b N N'} (hq : q.IsPush)
    {g : Hom Y' X'} (φ : Map g M' N') (p : Map a M M')
    (f : Hom Y X) (e : a.comp g = f.comp b) (s) :
    q.act ((hq.square φ p f e).act s) = φ.act (p.act s) := by
  rw [← comp_act, IsPush.square, IsPush.comp_lift, cast_act, comp_act]

theorem IsPush.square_isPush {q : Map b N N'} (hq : q.IsPush)
    {g : Hom Y' X'} {φ : Map g M' N'} (hφ : φ.IsPush)
    {p : Map a M M'} (hp : p.IsPush)
    (f : Hom Y X) (e : a.comp g = f.comp b) :
    (hq.square φ p f e).IsPush :=
  (hq.comp_iff _).mp <| (hφ.comp hp).congr e fun s => (hq.square_act φ p f e s).symm

def pushSq {g : Hom Y' X'} (φ : Map g M' N') (a : Hom X' X) (b : Hom Y' Y)
    (f : Hom Y X) (e : a.comp g = f.comp b) :
    Map f (M'.push a) (N'.push b) :=
  (N'.isPush b).square φ (M'.ofPush a) f e

theorem pushSq_act {g : Hom Y' X'} (φ : Map g M' N')
    (a : Hom X' X) (b : Hom Y' Y) (f : Hom Y X) (e : a.comp g = f.comp b) (s) :
    (N'.ofPush b).act ((φ.pushSq a b f e).act s) = φ.act ((M'.ofPush a).act s) :=
  (N'.isPush b).square_act _ _ _ _ _

theorem IsPush.pushSq {g : Hom Y' X'} {φ : Map g M' N'} (hφ : φ.IsPush)
    (a : Hom X' X) (b : Hom Y' Y) (f : Hom Y X) (e : a.comp g = f.comp b) :
    (φ.pushSq a b f e).IsPush :=
  (N'.isPush b).square_isPush hφ (M'.isPush a) f e

/-! ### Functoriality -/

section pull
variable {L K : Sh X}

def pull (u : Arrow M L) (f : Hom Y X) : Arrow (M.pull f) (L.pull f) :=
  u.pullSq f f (Hom.id Y) rfl

theorem pull_comp_toPull (u : Arrow M L) (f : Hom Y X) :
    (u.pull f).comp (M.toPull f) = (L.toPull f).comp u :=
  ext_act (pullSq_act u f f (Hom.id Y) rfl)

theorem pull_act (u : Arrow M L) (f : Hom Y X) (s) :
    (u.pull f).act ((M.toPull f).act s) = (L.toPull f).act (u.act s) :=
  pullSq_act u f f (Hom.id Y) rfl s

theorem pull_app (u : Arrow M L) (f : Hom Y X) (y) (a) :
    (u.pull f).app y ((M.toPull f).app y a) =
      (L.toPull f).app y (u.app (f.point y) a) :=
  congrArg (fun k : Map f M (L.pull f) => k.app y a) (u.pull_comp_toPull f)

@[simp] theorem id_pull (M : Sh X) (f : Hom Y X) :
    (Sh.id M).pull f = Sh.id (M.pull f) := (M.isPull f).cancel (pull_comp_toPull _ _)

theorem comp_pull (v : Arrow L K) (u : Arrow M L) (f : Hom Y X) :
    (v.comp u).pull f = (v.pull f).comp (u.pull f) := by
  apply (M.isPull f).cancel
  apply ext_act
  intro s
  simp only [comp_act, pull_act]

@[simp] theorem zero_pull (f : Hom Y X) :
    (0 : Arrow M L).pull f = 0 := by
  apply (M.isPull f).cancel
  rw [pull_comp_toPull, comp_zero, zero_comp]

theorem add_pull (u v : Arrow M L) (f : Hom Y X) :
    (u + v).pull f = u.pull f + v.pull f := by
  apply (M.isPull f).cancel
  rw [pull_comp_toPull, comp_add, add_comp, pull_comp_toPull, pull_comp_toPull]

theorem Bijective.pull {u : Arrow M L} (h : u.Bijective) (f : Hom Y X) :
    (u.pull f).Bijective :=
  isPull_id_iff.mp ((isPull_id_iff.mpr h).pullSq _ _ _ _)

end pull

section push
variable {L K : Sh Y}

def push (u : Arrow N L) (f : Hom Y X) : Arrow (N.push f) (L.push f) :=
  u.pushSq f f (Hom.id X) rfl

theorem ofPush_comp_push (u : Arrow N L) (f : Hom Y X) :
    (L.ofPush f).comp (u.push f) = u.comp (N.ofPush f) :=
  ext_act (pushSq_act u f f (Hom.id X) rfl)

theorem push_act (u : Arrow N L) (f : Hom Y X) (s) :
    (L.ofPush f).act ((u.push f).act s) = u.act ((N.ofPush f).act s) :=
  pushSq_act u f f (Hom.id X) rfl s

theorem push_app (u : Arrow N L) (f : Hom Y X) (y) (a) :
    (L.ofPush f).app y ((u.push f).app (f.point y) a) =
      u.app y ((N.ofPush f).app y a) :=
  congrArg (fun k : Map f (N.push f) L => k.app y a) (u.ofPush_comp_push f)

@[simp] theorem id_push (N : Sh Y) (f : Hom Y X) :
    (Sh.id N).push f = Sh.id (N.push f) := (N.isPush f).cancel (ofPush_comp_push _ _)

theorem comp_push (v : Arrow L K) (u : Arrow N L) (f : Hom Y X) :
    (v.comp u).push f = (v.push f).comp (u.push f) := by
  apply (K.isPush f).cancel
  apply ext_act
  intro s
  simp only [comp_act, push_act]

@[simp] theorem zero_push (f : Hom Y X) :
    (0 : Arrow N L).push f = 0 := by
  apply (L.isPush f).cancel
  rw [ofPush_comp_push, zero_comp, comp_zero]

theorem add_push (u v : Arrow N L) (f : Hom Y X) :
    (u + v).push f = u.push f + v.push f := by
  apply (L.isPush f).cancel
  rw [ofPush_comp_push, add_comp, comp_add, ofPush_comp_push, ofPush_comp_push]

theorem Bijective.push {u : Arrow N L} (h : u.Bijective) (f : Hom Y X) :
    (u.push f).Bijective :=
  isPush_id_iff.mp ((isPush_id_iff.mpr h).pushSq _ _ _ _)

end push

/-! ### Left and right exactness -/

section

variable {L K : Sh X}

theorem inj_iff (u : Arrow M L) :
    u.Injective ↔ ∀ {T : Sh X} (w : Arrow T M), u.comp w = 0 → w = 0 := by
  constructor
  · intro h _ w e
    exact h.cancel (by rw [e, comp_zero])
  · intro h x a b e
    have k := h _ u.ker_exact.comp_zero
    obtain ⟨z, hz⟩ := (u.ker_exact x (a - b)).mp (by rw [map_sub, e, sub_self])
    rw [k, zero_app] at hz
    exact sub_eq_zero.mp hz.symm

theorem surj_iff (u : Arrow M L) :
    u.Surjective ↔ ∀ {T : Sh X} (w : Arrow L T), w.comp u = 0 → w = 0 := by
  constructor
  · intro h _ w e
    exact h.cancel (by rw [e, zero_comp])
  · intro h x b
    exact (u.image_exact x b).mp (by rw [h _ u.image_exact.comp_zero, zero_app])

theorem Exact.exists_lift {u : Arrow M L} {v : Arrow L K}
    (h : u.Exact v) (hu : u.Injective) {g : Hom X Y} (φ : Map g N L)
    (e : v.comp φ = 0) : ∃! w : Map g N M, u.comp w = φ :=
  hu.exists_lift φ fun x a => (h x _).mp
    (congrArg (fun k : Map g N K => k.app x a) e)

theorem Exact.exists_descend {u : Arrow M L} {v : Arrow L K}
    (h : u.Exact v) (hv : v.Surjective) (φ : Map f L N)
    (e : φ.comp u = 0) : ∃! w : Map f K N, w.comp v = φ := by
  apply hv.exists_descend
  intro y b hb
  obtain ⟨a, rfl⟩ := (h _ _).mp hb
  exact congrArg (fun k : Map f M N => k.app y a) e

theorem exact_of_lift {u : Arrow M L} {v : Arrow L K} (e : v.comp u = 0)
    (h : ∀ {T : Sh X} (φ : Arrow T L), v.comp φ = 0 → ∃ w : Arrow T M, u.comp w = φ) :
    u.Exact v := by
  intro x b
  constructor
  · intro hb
    obtain ⟨a, rfl⟩ := (v.ker_exact x b).mp hb
    obtain ⟨w, hw⟩ := h _ v.ker_exact.comp_zero
    exact ⟨w.app x a, congrArg (fun k : Arrow _ L => k.app x a) hw⟩
  · rintro ⟨a, rfl⟩
    exact congrArg (fun k : Arrow M K => k.app x a) e

theorem exact_of_descend {u : Arrow M L} {v : Arrow L K} (e : v.comp u = 0)
    (h : ∀ {T : Sh X} (φ : Arrow L T), φ.comp u = 0 → ∃ w : Arrow K T, w.comp v = φ) :
    u.Exact v := by

  intro x b
  constructor
  · intro hb
    obtain ⟨w, hw⟩ := h _ u.image_exact.comp_zero
    apply (u.image_exact x b).mp
    rw [← hw, comp_app]
    exact (congrArg (w.app x) hb).trans (w.map_zero x)
  · rintro ⟨a, rfl⟩
    exact congrArg (fun k : Arrow M K => k.app x a) e

end

section diagram

variable {L K : Sh X} {L' K' : Sh Y}
variable {p : Map f M N} {q : Map f L L'} {r : Map f K K'}
variable {u : Arrow M L} {v : Arrow L K} {u' : Arrow N L'} {v' : Arrow L' K'}

theorem Injective.of_isPush (hu : u'.Injective) (hp : p.IsPush)
    (e : q.comp u = u'.comp p) : u.Injective := by
  rw [inj_iff]
  intro T w hw
  apply hp.cancel
  apply hu.cancel
  rw [← comp_assoc, ← e, comp_assoc, hw, comp_zero, comp_zero, comp_zero]

theorem Surjective.of_isPull (hu : u.Surjective) (hq : q.IsPull)
    (e : q.comp u = u'.comp p) : u'.Surjective := by
  rw [surj_iff]
  intro T w hw
  apply hq.cancel
  apply hu.cancel
  rw [comp_assoc, e, ← comp_assoc, hw, zero_comp, zero_comp, zero_comp]

theorem Exact.of_isPush (h : u'.Exact v') (hu : u'.Injective)
    (hp : p.IsPush) (hq : q.IsPush) (hr : r.IsPush)
    (e : q.comp u = u'.comp p) (d : r.comp v = v'.comp q) :
    u.Exact v := by
  apply exact_of_lift
  · apply hr.cancel
    rw [← comp_assoc, d, comp_assoc, e, ← comp_assoc, h.comp_zero, zero_comp, Map.comp_zero]
  · intro T φ hφ
    obtain ⟨z, hz, -⟩ := h.exists_lift hu (q.comp φ)
      (by rw [← comp_assoc, ← d, comp_assoc, hφ, Map.comp_zero])
    obtain ⟨w, hw, -⟩ := hp.unique (Hom.id X) z
    exact ⟨w, hq.cancel (by rw [← comp_assoc, e, comp_assoc, hw, hz])⟩

theorem Exact.of_isPull (h : u.Exact v) (hv : v.Surjective)
    (hp : p.IsPull) (hq : q.IsPull) (hr : r.IsPull)
    (e : q.comp u = u'.comp p) (d : r.comp v = v'.comp q) :
    u'.Exact v' := by
  apply exact_of_descend
  · apply hp.cancel
    rw [comp_assoc, ← e, ← comp_assoc, ← d, comp_assoc, h.comp_zero, Map.comp_zero, zero_comp]
  · intro T φ hφ
    obtain ⟨z, hz, -⟩ := h.exists_descend hv (φ.comp q)
      (by rw [comp_assoc, e, ← comp_assoc, hφ, zero_comp])
    obtain ⟨w, hw, -⟩ := hr.unique (Hom.id Y) z
    exact ⟨w, hq.cancel (by rw [comp_assoc, ← d, ← comp_assoc, hw, hz])⟩

theorem Injective.push (hu : u'.Injective) (f : Hom Y X) :
    (u'.push f).Injective :=
  hu.of_isPush (N.isPush f) (u'.ofPush_comp_push f)

theorem Surjective.pull (hu : u.Surjective) (f : Hom Y X) :
    (u.pull f).Surjective :=
  hu.of_isPull (L.isPull f) (u.pull_comp_toPull f).symm

theorem Exact.push (h : u'.Exact v') (hu : u'.Injective) (f : Hom Y X) :
    (u'.push f).Exact (v'.push f) :=
  h.of_isPush hu (N.isPush f) (L'.isPush f) (K'.isPush f)
    (u'.ofPush_comp_push _) (v'.ofPush_comp_push _)

theorem Exact.pull (h : u.Exact v) (hv : v.Surjective) (f : Hom Y X) :
    (u.pull f).Exact (v.pull f) :=
  h.of_isPull hv (M.isPull f) (L.isPull f) (K.isPull f)
    (u.pull_comp_toPull f).symm (v.pull_comp_toPull f).symm

end diagram

/-! ### Scalar compatibility -/

theorem smul_comp {Z : Space} {P : Sh Z} {g : Hom Z Y}
    (c : O Z) (ψ : Map g N P) (φ : Map f M N) :
    (c • ψ).comp φ = c • ψ.comp φ := rfl

theorem comp_smul {Z : Space} {P : Sh Z} {g : Hom Z Y}
    (ψ : Map g N P) (c : O Y) (φ : Map f M N) :
    ψ.comp (c • φ) = g.reg c • ψ.comp φ :=
  ext fun _ _ => ψ.map_smulO _ _ _

theorem smul_pull {L : Sh X} (c : O X) (u : Arrow M L) (f : Hom Y X) :
    (c • u).pull f = f.reg c • u.pull f := by
  apply (M.isPull f).cancel
  rw [pull_comp_toPull, comp_smul, smul_comp, pull_comp_toPull]

theorem smul_push {L : Sh Y} (c : O X) (u : Arrow N L) (f : Hom Y X) :
    (f.reg c • u).push f = c • u.push f := by
  apply (L.isPush f).cancel
  rw [ofPush_comp_push, smul_comp, comp_smul, ofPush_comp_push]

end Map

theorem QC.pullCanonical (h : M.QC) (f : Hom Y X) : (M.pull f).QC :=
  h.pull (M.isPull f)

theorem LocallyFree.pullCanonical {ι} (h : M.LocallyFree ι) (f : Hom Y X) :
    (M.pull f).LocallyFree ι := h.pull (M.isPull f)

/-- Chartability of one pullback implies chartability of all pullbacks
factoring through it. -/
theorem Charted.factor {φ : Map f M N} {ψ : Map a M M'}
    (h : N.Charted) (hφ : φ.IsPull) (hψ : ψ.IsPull)
    (g : Hom X' Y) (e : f.comp g = a) : M'.Charted := by
  subst a
  obtain ⟨v, hv, -⟩ := hφ.unique g ψ
  exact h.pull ((hφ.comp_iff v).mp (hv.symm ▸ hψ))

theorem QC.factor {φ : Map f M N} {ψ : Map a M M'}
    (h : N.QC) (hφ : φ.IsPull) (hψ : ψ.IsPull)
    (g : Hom X' Y) (e : f.comp g = a) : M'.QC := by
  subst a
  obtain ⟨v, hv, -⟩ := hφ.unique g ψ
  exact h.pull ((hφ.comp_iff v).mp (hv.symm ▸ hψ))

theorem LocallyFree.factor {ι} {φ : Map f M N} {ψ : Map a M M'}
    (h : N.LocallyFree ι) (hφ : φ.IsPull) (hψ : ψ.IsPull)
    (g : Hom X' Y) (e : f.comp g = a) : M'.LocallyFree ι := by
  subst a
  obtain ⟨v, hv, -⟩ := hφ.unique g ψ
  exact h.pull ((hφ.comp_iff v).mp (hv.symm ▸ hψ))

end OAI.NumberTheory.BSD.AG.Sh
