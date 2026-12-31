module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.DrawSES

/-!
# Signed-null rectangle theorem interface (existence, functoriality,
# vertical exactness)

`SignedAPI P c` is for a given group, packets and catalog.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {E : Point}

/-- Signed extension data. Picture the `ink` as marking the origin. -/
structure Jacket (P : Packets K) (X : Rectangular K E) where
  S : Signed P E
  ink : X.A → S.A

structure Jacket.OK {P : Packets K} {X : Rectangular K E} (J : Jacket P X)
    (c : Catalog (Profile K) (Pole K)) : Prop where
  rect : X.OK c
  signed : J.S.OK c
  weight : J.S.t = X.t
  iso : DrawsIso X.W J.S.bare.W J.ink
  fills : Fills J.S.stage

/-- Full-faithfulness means: extend any arrow given on rectangles, uniquely.
Applies also shifted via twisting the source and/or target. The hypothesis
that the rectangular arrow is a function on ambient is no restriction, by
extending arbitrarily. -/
structure SignedAPI (P : Packets K) (c : Catalog (Profile K) (Pole K)) : Prop where
  exists_jacket {E : Point} (X : Rectangular K E) : X.OK c → ∃ J : Jacket P X, J.OK c
  directed {E : Point} {S : Signed P E} : S.OK c → Directed (· ≤ ·) S.stage
  extend {E : Point} {S T : Signed P E} : S.OK c → T.OK c → ∀ {f : S.A → T.A},
    Draws S.bare.W T.bare.W f → ∃ g, Draws S.stage T.stage g ∧ Same S.bare.W g f
  unique {E : Point} {S T : Signed P E} : S.OK c → T.OK c → ∀ {f g : S.A → T.A},
    Draws S.stage T.stage f → Draws S.stage T.stage g →
    Same S.bare.W f g → Same S.stage f g
  ses {E : Point} {S T U : Signed P E} : S.OK c → T.OK c → U.OK c →
    S.t.w = T.t.w → U.t.w = T.t.w → S.t.b = T.t.b → U.t.b = T.t.b →
    ∀ {f : S.A → T.A} {g : T.A → U.A},
    Draws S.stage T.stage f → Draws T.stage U.stage g →
    DrawsSES S.bare.W T.bare.W U.bare.W f g →
    DrawsSES S.stage T.stage U.stage f g

variable {P : Packets K} {c : Catalog (Profile K) (Pole K)}
  {X Y Z : Rectangular K E} {J : Jacket P X} {L : Jacket P Y} {M : Jacket P Z}

namespace SignedAPI

/-- Existence-uniqueness packaged for ambient linear lifts between jackets. -/
theorem ink (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f) :
    ∃! g : J.S.A →ₗ[E.R] L.S.A, Draws J.S.stage L.S.stage g ∧
      Same X.W (g ∘ J.ink) (L.ink ∘ f) := by
  obtain ⟨i,hi,p,_⟩ := h.iso.inverse h.rect.toRect.mono.directed_le
  obtain ⟨g,hg,q⟩ := H.extend h.signed l.signed (l.iso.draws.comp (hf.comp hi.draws))
  have eq : Same X.W (g ∘ J.ink) (L.ink ∘ f) := by
    intro d x hx
    exact (q d ((h.iso.draws d).mem hx)).trans (congrArg (L.ink ∘ f) (p d hx))
  refine ⟨hg.linear (H.directed h.signed) h.fills, ⟨hg,eq⟩, fun g' ⟨h',q'⟩ => ?_⟩
  refine LinearMap.ext (congrFun ((H.unique h.signed l.signed h' hg ?_).ext h.fills))
  intro d y hy
  obtain ⟨x,hx,rfl⟩ := h.iso.surj d hy
  exact (q' d hx).trans (eq d hx).symm

noncomputable def lift (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f) : J.S.A →ₗ[E.R] L.S.A :=
  (H.ink h l hf).exists.choose

theorem lift_draws (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f) :
    Draws J.S.stage L.S.stage (H.lift h l hf) :=
  (H.ink h l hf).exists.choose_spec.1

theorem lift_mem (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f)
    {d} (hd : P.Null d) {x} (hx : x ∈ J.S.W d) :
    H.lift h l hf x ∈ L.S.W d :=
  (H.lift_draws h l hf ⟨d,hd⟩).mem hx

theorem lift_ink (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f)
    {b} {x} (hx : x ∈ X.W b) :
    H.lift h l hf (J.ink x) = L.ink (f x) :=
  (H.ink h l hf).exists.choose_spec.2 b hx

theorem lift_eq (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f : X.A → Y.A} (hf : Draws X.W Y.W f)
    {g : J.S.A →ₗ[E.R] L.S.A} (mem : ∀ d, P.Null d → ∀ x, x ∈ J.S.W d → g x ∈ L.S.W d)
    (eq : ∀ b x, x ∈ X.W b → g (J.ink x) = L.ink (f x)) :
    H.lift h l hf = g :=
  (H.ink h l hf).unique (H.ink h l hf).exists.choose_spec
    ⟨Draws.of_lin (fun d => mem d.1 d.2),fun b _ hx => eq b _ hx⟩

theorem lift_id (H : SignedAPI P c) (h : J.OK c)
    {f : X.A → X.A} (hf : Draws X.W X.W f) (e : Same X.W f id) :
    H.lift h h hf = LinearMap.id :=
  H.lift_eq h h hf (fun _ _ _ => id) (fun b _ hx => congrArg J.ink (e b hx).symm)

theorem lift_comp (H : SignedAPI P c) (h : J.OK c) (l : L.OK c) (m : M.OK c)
    {f : X.A → Y.A} {g : Y.A → Z.A} {k : X.A → Z.A}
    (hf : Draws X.W Y.W f) (hg : Draws Y.W Z.W g) (hk : Draws X.W Z.W k)
    (e : Same X.W k (g ∘ f)) :
    H.lift h m hk = (H.lift l m hg).comp (H.lift h l hf) := by
  refine H.lift_eq h m hk (fun _ hd _ hx =>
    H.lift_mem l m hg hd (H.lift_mem h l hf hd hx)) ?_
  intro b x hx
  rw [LinearMap.comp_apply,H.lift_ink h l hf hx,H.lift_ink l m hg ((hf b).mem hx),e b hx]
  rfl

theorem lift_add (H : SignedAPI P c) (h : J.OK c) (l : L.OK c)
    {f g k : X.A → Y.A} (hf : Draws X.W Y.W f) (hg : Draws X.W Y.W g)
    (hk : Draws X.W Y.W k) (e : Same X.W k (fun x => f x + g x)) :
    H.lift h l hk = H.lift h l hf + H.lift h l hg := by
  refine H.lift_eq h l hk (fun d hd _ hx =>
    (L.S.W d).add_mem (H.lift_mem h l hf hd hx) (H.lift_mem h l hg hd hx)) ?_
  intro b x hx
  rw [LinearMap.add_apply,H.lift_ink h l hf hx,H.lift_ink h l hg hx,e b hx]
  exact ((l.iso.draws b).add ((hf b).mem hx) ((hg b).mem hx)).symm

theorem lift_ses (H : SignedAPI P c) (h : J.OK c) (l : L.OK c) (m : M.OK c)
    {f : X.A → Y.A} {g : Y.A → Z.A}
    (wx : X.t.w = Y.t.w) (wz : Z.t.w = Y.t.w)
    (bx : X.t.b = Y.t.b) (bz : Z.t.b = Y.t.b)
    (hf : Draws X.W Y.W f) (hg : Draws Y.W Z.W g) (ses : DrawsSES X.W Y.W Z.W f g) :
    DrawsSES J.S.stage L.S.stage M.S.stage (H.lift h l hf) (H.lift l m hg) :=
  H.ses h.signed l.signed m.signed
    (by rwa [h.weight,l.weight]) (by rwa [m.weight,l.weight])
    (by rwa [h.weight,l.weight]) (by rwa [m.weight,l.weight])
    (H.lift_draws h l hf) (H.lift_draws l m hg)
    (ses.iso hf hg h.iso l.iso m.iso
      (fun _ _ hx => H.lift_ink h l hf hx) (fun _ _ hx => H.lift_ink l m hg hx))

end SignedAPI

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
