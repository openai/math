module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Interior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape.Parameter.Incline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Motion

/-!
# Matching clusters and sheets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

open Shape.Parameter

/-- Interior test hom for a point. -/
def Point.test (P : p.Point i) : L →ₐ[ℂ] ProbeField q :=
  AlgHom.comp { (bridge q).toRingHom with commutes' := bridge_arch q } P.hom

def Fits (P : p.Point i) (D : SpotChart q) : Prop :=
  D.Accepts P.test

lemma fits {extra} (h : Models s extra) (P : p.Point i) :
    ∃ D, Fits P D ∧ extra i P.test D :=
  h i P.test ((congrArg (bridge q) P.value).trans i.bridge_edge)

namespace Fits

variable {P Q : p.Point i} {D : SpotChart q} (f : Fits P D)
include f

lemma stab (hh : Fixes (E q) h) :
    Carries h P P ↔ Sheet.Takes h D.attached D.attached := by
  rw [Sheet.takes_iff _ hh]
  have e := f _ (Runs.one_iff.mpr hh).toInterior
  rw [← D.attached_x] at e
  change (∀ a, bridge q (h ((bridge q).symm (bridge q (P a)))) = bridge q (P a)) ↔
    bridge q (h ((bridge q).symm (bridge q _))) = _ at e
  simpa only [Carries, RingEquiv.symm_apply_apply, (bridge q).injective.eq_iff] using e

lemma trace_exists :
    ∃ j : L →ₐ[ℂ] D.shape.W, ∀ a, D.attached.map (j a) = P a := by
  choose g e using fun a : L => Ambient.in_range D.shape.modest D.attached.map.toRingHom
    (x := P a) (fun h (hh : Sheet.Takes h D.attached D.attached) =>
      ((f.stab hh.fixes).mpr hh) a)
  change ∀ a, D.attached.map (g a) = _ at e
  have inj := D.attached.map.injective
  exact ⟨{
    toFun := g
    map_zero' := inj (by simp [e])
    map_one' := inj (by simp [e])
    map_mul' := fun _ _ => inj (by simp [e])
    map_add' := fun _ _ => inj (by simp [e])
    commutes' := fun a => inj ((e _).trans ((P.arch a).trans
      ((D.attached.map.restrictScalars ℂ).commutes a).symm))
  },e⟩

/-- Map the cover algebra to the chart field. -/
def send := f.trace_exists.choose

lemma send_map (a) : D.attached.map (f.send a) = P a := f.trace_exists.choose_spec a

/-- Sheet induces a point. -/
def read (u : D.parameter.Sheet) : p.Point i where
  hom := (u.map.restrictScalars ℂ).comp f.send
  value := by
    obtain ⟨h,c⟩ := D.attached.conjugate u
    change u.map (f.send s) = _
    rw [← c _,send_map,P.at_s,c.fixes _ (FE i.edge_mem)]

lemma read_apply (u a) : f.read u a = u.map (f.send a) := rfl

lemma read_attached : f.read D.attached = P := Point.ext f.send_map

variable {u v : D.parameter.Sheet}

lemma carries (c : Sheet.Takes h u v) : Carries h (f.read u) (f.read v) :=
  fun _ => c _

lemma takes (hh : Fixes (E q) h) (c : Carries h (f.read u) (f.read v)) :
    Sheet.Takes h u v := by
  obtain ⟨a,ca⟩ := D.attached.conjugate u
  obtain ⟨b,cb⟩ := v.conjugate D.attached
  have t := (f.carries cb).mul (c.mul (f.carries ca))
  rw [f.read_attached] at t
  have t := (f.stab (cb.fixes.mul (hh.mul ca.fixes))).mp t
  simpa using (cb.inv.mul t).mul ca.inv

lemma read_injective : Function.Injective f.read :=
  fun _ _ e => Sheet.ext (f.takes Fixes.one (by rw [e]; exact Carries.one))

lemma cluster (u) : Cluster P (f.read u) := by
  obtain ⟨h,c⟩ := D.attached.conjugate u
  have t := f.carries c
  rw [f.read_attached] at t
  exact ⟨h,c.fixes,t⟩

lemma read_exists (l : Cluster P Q) : ∃ u, f.read u = Q := by
  obtain ⟨h,hh,c⟩ := l
  obtain ⟨u,t⟩ := D.attached.post hh
  have tc := f.carries t
  rw [f.read_attached] at tc
  exact ⟨u,tc.unique c⟩

lemma captured (u x) : Captured (E q) (f.read u) (u.map x) :=
  fun _ hh c => f.takes hh c _

lemma mem (u) {x} (hx : Captured (E q) (f.read u) x) :
    ∃ a, u.map a = x :=
  Ambient.in_range D.shape.modest u.map.toRingHom fun h (t : Sheet.Takes h u u) =>
    hx h t.fixes (f.carries t)

lemma branch :
    Branch (f.read u) (f.read v) ↔ u.Related v := by
  constructor
  · rintro ⟨h,hh,c⟩; exact ⟨h,hh,f.takes (hh.mono EB) c⟩
  · rintro ⟨h,hh,c⟩; exact ⟨h,hh,f.carries c⟩

def side (b : D.shape.Side) := f.read (D.parameter.here b)

lemma side_exists (l : Cluster P Q) : ∃ b, Branch (f.side b) Q := by
  obtain ⟨u,rfl⟩ := f.read_exists l
  exact (D.parameter.bay_exists u).imp fun _ => f.branch.mpr

variable (b : D.shape.Side)

lemma side_size : (f.side b).branchSize = D.shape.ord D.f b := by
  have e : {Q | Branch (f.side b) Q} = f.read '' (D.parameter.bay b) := by
    ext Q
    constructor
    · intro (l : Branch _ _)
      obtain ⟨u,rfl⟩ := f.read_exists ((f.cluster _).trans l.cluster)
      exact ⟨u,f.branch.mp l,rfl⟩
    · rintro ⟨u,h,rfl⟩; exact f.branch.mpr h
  rw [Point.branchSize,e,Set.ncard_image_of_injective _ f.read_injective,D.parameter.card_bay]

lemma side_norm (a : L) :
    ‖D.shape.face b (f.send a)‖ = (f.side b).vert a :=
  (D.parameter.here_norm b _).symm

lemma signals : D.Signals P.test b (f.side b).vert := by
  intro t α h w e o
  have r : f.send t = D.shape.j w + algebraMap _ _ α := by
    apply (show Function.Injective D.attached.map from D.attached.map.injective)
    rw [send_map,map_add,AlgHom.commutes]
    apply (bridge q).injective
    rw [map_add,D.attached_j,bridge_cp,add_comm]
    exact e
  have fresh : Fresh q (D.shape.face b (f.send t)) := by
    rw [r,map_add,AlgHom.commutes]
    exact (D.shape.face_fresh b w o).add _ h
  intro a
  rw [← side_norm,map_sub,f.send.commutes,map_sub,
    show D.shape.face b (algebraMap _ _ a) = _ from
      ((D.shape.face b).restrictScalars ℂ).commutes a]
  exact fresh_complex.mp fresh a

omit f in
private lemma few (s : Shape q) (a b c : s.Side) : a = b ∨ a = c ∨ b = c := by
  cases s with
  | disk => exact Or.inl (Subsingleton.elim ..)
  | ann => cases a <;> cases b <;> cases c <;> simp

lemma two {S : p.Point i} (l : Cluster P Q) (m : Cluster P S) :
    Branch P Q ∨ Branch P S ∨ Branch Q S := by
  obtain ⟨a,ha⟩ := f.side_exists Link.refl
  obtain ⟨b,hb⟩ := f.side_exists l
  obtain ⟨c,hc⟩ := f.side_exists m
  rcases few _ a b c with rfl | rfl | rfl
  · exact .inl (ha.symm.trans hb)
  · exact .inr (.inl (ha.symm.trans hc))
  · exact .inr (.inr (hb.symm.trans hc))

lemma disk (d : D.shape = .disk) (l : Cluster P Q) : Branch P Q := by
  obtain ⟨a,ha⟩ := f.side_exists Link.refl
  obtain ⟨b,hb⟩ := f.side_exists l
  have : Subsingleton D.shape.Side := by rw [d]; infer_instance
  cases Subsingleton.elim a b
  exact ha.symm.trans hb

variable {outer : Widget q L → Prop}

lemma guard_side (g : D.Guard s outer P.test) (d : D.shape ≠ .disk) :
    ∃ b, outer (f.side b).vert :=
  (g d).imp fun b h => h _ (f.side b).gauss_s (f.signals b)

lemma guard (g : D.Guard s outer P.test) (l : Cluster P Q) (n : ¬ Branch P Q) :
    outer P.vert ∨ outer Q.vert := by
  obtain ⟨b,h⟩ := f.guard_side g (fun d => n (f.disk d l))
  rcases (f.two l (f.cluster (D.parameter.here b))).resolve_left n with e | e
  · exact .inl (e.vert.symm ▸ h)
  · exact .inr (e.vert.symm ▸ h)

lemma asym (eqv : Function.Injective (D.shape.ord D.f)) (l : Cluster P Q)
    (e : Q.branchSize = P.branchSize) :
    Branch P Q := by
  obtain ⟨a,ha⟩ := f.side_exists Link.refl
  obtain ⟨b,hb⟩ := f.side_exists l
  rw [← Point.branchSize_eq ha, ← Point.branchSize_eq hb,side_size,side_size] at e
  cases eqv e
  exact ha.symm.trans hb

lemma lock (M : p.Motion q) (lock : D.Lock M.σ M.op i P.test)
    (l : Cluster P Q) (n : ¬ Branch P Q) :
    ∃ e, Branch P (M.back e P) := by
  obtain ⟨e,eqv,h,hh,c⟩ := lock fun d => n (f.disk d l)
  refine ⟨e,M.lock _ _ ?_ (fun _ => f.asym eqv)⟩
  have runs := M.sweeps.runs.inv.mul (Runs.ofInterior hh)
  rw [inv_mul_cancel] at runs
  exact ⟨_,Runs.one_iff.mp runs,fun a =>
    congrArg M.lift.symm ((bridge q).symm_apply_eq.mpr (c a))⟩

end Fits
end Projects

namespace Models

open Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} (p : Projects s) {outer : Widget q L → Prop}

lemma two {extra : Spot q → _} (h : Models s extra) : p.Two q := by
  intro i P Q S
  obtain ⟨_,f,_⟩ := fits h P
  exact f.two

lemma Guarded.guard (h : Guarded s outer) : p.Guard outer := by
  intro i P Q
  obtain ⟨_,f,g⟩ := fits h P
  exact f.guard g

variable {p}

lemma Disks.branch (h : Disks q s)
    {i : Spot q} {P Q : p.Point i} : Cluster P Q → Branch P Q := by
  obtain ⟨_,f,g⟩ := fits h P
  exact f.disk g

lemma Locked.locks (M : p.Motion q) (h : Locked s M.σ M.op) : M.Locks := by
  intro i P Q
  obtain ⟨_,f,g⟩ := fits h P
  exact f.lock M g

end Models
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
