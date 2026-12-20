module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Relation

/-!
# Reduction to dagger-finite base

Evaluate a probe transition on the tester of a probe-pair. Descend this one
ring element to a dagger-finite base. The cocycle identity descends by
testing on a probe-triple and using injectivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

open CategoryTheory _root_.AlgebraicGeometry AGp.UVBase

variable {K R T S : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing S]
    {A : AGp (Sp K)}

variable {p : ℕ} {P Q : Probe A} {s : K →+* R}

lemma Lies.over {l : P.B →+* Q.B} (h : Lies P Q l) {z : Q.B →+* T} {a : K →+* T} :
    (z.comp l).comp P.base = a ↔ z.comp Q.base = a := by rw [RingHom.comp_assoc,h.base]

namespace Product

variable (D : Product P P)

lemma matched {z : D.obj.B →+* T} {i : R →+* T}
    (h : z.comp D.obj.base = i.comp s) : Match P s i (z.comp D.l) (z.comp D.r) :=
  ⟨D.left.over.mpr h,D.proj_eq _⟩

variable (F : Tester p s D.obj.base)

lemma specialize (t : WC p T) (i : R →+* T) (x y : P.B →+* T) (h : Match P s i x y) :
    ∃ f : F.W →+* T, f.comp F.i = i ∧
      f.comp (F.x.comp D.l) = x ∧ f.comp (F.x.comp D.r) = y := by
  obtain ⟨z,rfl,rfl⟩ := D.lift_exists _ _ h.proj
  obtain ⟨f,fi,fx⟩ := F.exists_eval t i z (D.left.over.mp h.left)
  exact ⟨f,fi,by rw [← RingHom.comp_assoc, fx],by rw [← RingHom.comp_assoc, fx]⟩

lemma transition (w : F.W) :
    ∃ c : Transition P (WC p) s,
      c.val F.wc F.i _ _ (D.matched F.over) = w := by
  choose e ei el er using fun {T : Type} [CommRing T] => D.specialize F (T := T)
  have ext {T : Type} [CommRing T] (t : WC p T) {f g : F.W →+* T}
      (hi : f.comp F.i = g.comp F.i)
      (hl : f.comp (F.x.comp D.l) = g.comp (F.x.comp D.l))
      (hr : f.comp (F.x.comp D.r) = g.comp (F.x.comp D.r)) :
      f = g := F.ext t hi (D.ext hl hr)
  refine ⟨⟨fun t i x y h => e t i x y h w, ?_⟩, ?_⟩
  · intro T S _ _ t d φ i x y h
    exact RingHom.congr_fun (ext d (f := φ.comp _) (by rw [RingHom.comp_assoc,ei,ei])
      (by rw [RingHom.comp_assoc,el,el]) (by rw [RingHom.comp_assoc,er,er])) _
  · exact RingHom.congr_fun (ext F.wc (g := .id _) (ei ..) (el ..) (er ..)) _

end Product

namespace Transition

variable (c : Transition P (WC p) s)

private def error (t : WC p T) (i : R →+* T) (x y z : P.B →+* T)
    (h : Match P s i x y) (k : Match P s i y z) :=
  c.val t i x z (h.trans k) - (c.val t i x y h + c.val t i y z k)

private lemma error_nat (t : WC p T) (d : WC p S) (φ : T →+* S)
    (i : R →+* T) (x y z : P.B →+* T) (h : Match P s i x y) (k : Match P s i y z) :
    φ (c.error t i x y z h k) = c.error d _ _ _ _ (h.map φ) (k.map φ) := by
  unfold error
  rw [map_sub,map_add,c.natural _ d,c.natural _ d,c.natural _ d]

private lemma reflect (hR : DagFinite p R)
    (hS : WTest p S) (ρ : R →+* S) (hρ : Function.Injective ρ)
    (H : ∀ {U : Type} [CommRing U] (d : WTest p U) (j : S →+* U) (i : R →+* U),
      i = j.comp ρ → ∀ x y z h k, c.error d.wc i x y z h k = 0) :
    c.Cocycle := by
  intro T _ t i x y z h k
  apply sub_eq_zero.mp
  change c.error t i x y z h k = 0
  obtain ⟨D⟩ : Nonempty (Product P P) := inferInstance
  obtain ⟨a,rfl,rfl⟩ := D.lift_exists x y h.proj
  obtain ⟨E⟩ : Nonempty (Product D.obj P) := inferInstance
  obtain ⟨b,rfl,rfl⟩ := E.lift_exists a z ((D.right.proj a).symm.trans k.proj)
  obtain ⟨F⟩ : Nonempty (Tester p s E.obj.base) := inferInstance
  obtain ⟨f,rfl,rfl⟩ := F.exists_eval t i b (E.right.over.mp k.right)
  have h' := D.matched (E.left.over.mpr F.over)
  have k' : Match P s F.i ((F.x.comp E.l).comp D.r) (F.x.comp E.r) :=
    ⟨h'.right,(D.right.proj _).trans ((E.left.proj _).trans (E.right.proj _).symm)⟩
  suffices c.error F.wc F.i _ _ _ h' k' = 0 from
    (c.error_nat F.wc t f F.i _ _ _ h' k').symm.trans (by rw [this,map_zero])
  obtain ⟨U,_,d,φ,j,inj,hj⟩ := F.extend_test E.obj.good hR hS ρ hρ
  apply inj
  rw [map_zero,c.error_nat _ d.wc]
  exact H d j _ hj ..

end Transition

/-- Reduction to the dagger-finite comparison with unrestricted WC tests. -/
lemma h1_descend (hK : DagFinite p K) (hR : WTest p R)
    (H : ∀ {B : Type} [CommRing B], DagFinite p B → ∀ (s' : K →+* B), P.H1Surj (WC p) s') :
    P.H1Surj (WTest p) s := by
  intro c hc
  obtain ⟨D⟩ : Nonempty (Product P P) := inferInstance
  obtain ⟨F⟩ : Nonempty (Tester p s D.obj.base) := inferInstance
  have tF := F.test D.obj.flat hR
  obtain ⟨B,_,s',ρ,hB,inj,rfl,G,w,g,gi,gx,gw⟩ :=
    F.descend hK hR.wc (c.val tF F.i _ _ (D.matched F.over))
  obtain ⟨c',rfl⟩ := D.transition G w
  have eq {T : Type} [CommRing T] (t : WTest p T) (j : R →+* T) (x y : P.B →+* T)
      (h : Match P (ρ.comp s') j x y) :
      c'.val t.wc (j.comp ρ) x y ⟨h.left,h.proj⟩ = c.val t j x y h := by
    obtain ⟨f,rfl,rfl,rfl⟩ := D.specialize F t.wc _ _ _ h
    rw [← c.natural tF t f _ _ _ (D.matched F.over),← gw,← RingHom.comp_apply]
    refine (c'.natural' _ ?_ ?_ ?_).symm
    · rw [RingHom.comp_assoc,gi]; rfl
    · rw [RingHom.comp_assoc,← RingHom.comp_assoc _ _ g,gx]
    · rw [RingHom.comp_assoc,← RingHom.comp_assoc _ _ g,gx]
  have hc' : c'.Cocycle := by
    apply c'.reflect hB hR ρ inj
    rintro T _ t j _ rfl x y z h k
    have h' : Match P (ρ.comp s') j x y := ⟨h.left,h.proj⟩
    have k' : Match P (ρ.comp s') j y z := ⟨k.left,k.proj⟩
    unfold Transition.error
    rw [eq t j _ _ (h'.trans k'),eq t j _ _ h',eq t j _ _ k']
    exact sub_eq_zero.mpr (hc t j _ _ _ h' k')
  obtain ⟨a,b,ha,hab⟩ := H hB s' c' hc'
  refine ⟨⟨fun t i x y h => a.val t (i.comp ρ) x y ⟨h.left,h.proj⟩,
      fun t d φ i x y h => a.natural t d φ _ _ _ ⟨h.left,h.proj⟩⟩,
    ⟨fun t i x h => b.val t.wc (i.comp ρ) x h,
      fun t d φ i x h => b.natural t.wc d.wc φ _ x h⟩,
    ?_, ?_⟩
  · intro T _ t i x y z h k
    exact ha t (i.comp ρ) _ _ _ ⟨h.left,h.proj⟩ ⟨k.left,k.proj⟩
  · intro T _ t i x y h
    exact (eq t i x y h).symm.trans (hab t.wc _ _ _ _)

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe
