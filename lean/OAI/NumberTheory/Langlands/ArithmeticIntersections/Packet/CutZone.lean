module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic

/-!
# Nominal supports of cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise
variable {s t : Set Wire} {a : Mat} {e : Frame a}

namespace Key

/-- Keys addressing only wires in `s`. -/
def zone (s : Set Wire) : Set Key := {k | ↑k.1.support ⊆ s}

theorem zone_mono (h : s ⊆ t) : zone s ⊆ zone t :=
  fun _ hk => Set.Subset.trans hk h

theorem zone_rename {g : Sym} (hg : ∀ w ∈ s, g • w = w) {k} (h : k ∈ zone s) :
    rename g k = k :=
  rename_of_mem _ _ (fun w hw => hg w (h hw))

/-- All wires mentioned. -/
def wires (v : Set Key) : Set Wire := {w | ∃ k ∈ v, w ∈ k.1.support}

theorem subset_zone {v : Set Key} :
    v ⊆ zone s ↔ wires v ⊆ s :=
  ⟨fun h _ ⟨_,hk,hw⟩ => h hk hw, fun h _ hk _ hw => h ⟨_,hk,hw⟩⟩

theorem wires_local {v : Set Key} (h : v.Finite) : Local (wires v) := by
  have hv : wires v ⊆ ⋃ k ∈ v, (k.1.support : Set Wire) :=
    fun _ ⟨_,hk,hw⟩ => Set.mem_biUnion hk hw
  exact .of_finite ((h.biUnion (fun _ _ => Finset.finite_toSet _)).subset hv)

theorem wires_rename (g : Sym) (v : Set Key) :
    wires (rename g '' v) = g • wires v := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨_, ⟨k,hk,rfl⟩,hw⟩
    exact ⟨k,hk,by simpa using hw⟩
  · rintro ⟨k,hk,hw⟩
    exact ⟨_, ⟨k,hk,rfl⟩,by simpa using hw⟩

end Key

namespace Frame

theorem supports (h : e.range ⊆ Key.zone s) : Supports s e :=
  fun _ hg => Frame.ext fun i => Key.zone_rename hg (h (e.mem_range i))

theorem supported (e : Frame a) : Supported e :=
  (supports (Key.subset_zone.mpr Set.Subset.rfl)).supported (Key.wires_local e.finite_range)

theorem supports_iff (hs : Local s) :
    Supports s e ↔ e.range ⊆ Key.zone s := by
  refine ⟨fun h => ?_, supports⟩
  rw [Key.subset_zone, ← hs.supports_iff (Key.wires_local e.finite_range)]
  intro g hg
  rw [← Key.wires_rename, ← Frame.range_smul, h g hg]

end Frame

variable {A : Type} [CommRing A] [LinearOrder A]
variable {S : MobilePP A} {X : Cut S} {p : S.pred a}

open Cut

theorem Supports.zone (hx : Supports s X) (hs : Local s) : X.In (Key.zone s) := by
  rw [in_iff, Key.subset_zone, ← hs.supports_iff (Key.wires_local (Finset.finite_toSet _))]
  intro g hg
  rw [← Key.wires_rename]
  congr 1
  have h := Cut.keys_smul g X
  rw [hx g hg, ← Finset.coe_inj, Finset.coe_map] at h
  exact h.symm

theorem Cut.In.smul_eq_map (h : X.In (Key.zone s)) {g : Sym}
    (hg : ∀ w ∈ s, g • w = w) : g • X = X.map (S.rename g) := by
  obtain ⟨a,e,p,rfl,he⟩ := h.exists_frame
  rw [smul_place, Frame.supports he g hg, map_place]; rfl

theorem Supports.place (he : Supports s e) (hp : Supports s p) : Supports s (Cut.place e p) :=
  fun g hg => by rw [smul_place, he g hg, hp g hg]

theorem Supports.map_rename (hx : Supports s X) (hs : Local s)
    {g : Sym} (hg : ∀ w ∈ s, g • w = w) :
    X.map (S.rename g) = X := by
  rw [← (hx.zone hs).smul_eq_map hg, hx g hg]

/-- All shadows are supported, even in frames outside the zone. -/
theorem Supports.shadow (hx : Supports s X) (hs : Local s) (e : Frame a) :
    Supports s (Cut.shadow e X) := by
  intro g hg
  change S.rename g (Cut.shadow e X) = _
  rw [← shadow_map, hx.map_rename hs hg]

theorem Supports.of_place (h : Supports s (Cut.place e p)) (hs : Local s) : Supports s p := by
  simpa using h.shadow hs e

theorem Supports.exists_place (hx : Supports s X) (hs : Local s) :
    ∃ (a : Mat) (e : Frame a) (p : S.pred a),
      X = Cut.place e p ∧ Supports s e ∧ Supports s p := by
  obtain ⟨_,_,_,rfl,he⟩ := (hx.zone hs).exists_frame
  exact ⟨_,_,_,rfl,Frame.supports he,hx.of_place hs⟩

theorem Apart.shadow {Z : Type*} [SMul Sym Z] {z : Z}
    (hx : Apart z X) (e : Frame a) : Apart z (Cut.shadow e X) :=
  hx.mono fun _ hs h => h.shadow hs e

theorem Apart.of_place {Z : Type*} [SMul Sym Z] {z : Z}
    (h : Apart z (Cut.place e p)) : Apart z p :=
  h.mono fun _ hs h => h.of_place hs

theorem Apart.place {Z : Type*} [MulAction Sym Z] {z : Z}
    (he : Apart z e) (hp : Apart z p) : Apart z (Cut.place e p) :=
  (he.prod hp).mono fun _ _ h =>
    (supports_prod.mp h).1.place (supports_prod.mp h).2

theorem Cut.supported {S : RawSpace A} (X : Cut S) : Supported X := by
  obtain ⟨a,e,p,rfl⟩ := X.exists_place
  obtain ⟨s,hs,h⟩ := e.supported.prod (S.exists_local p)
  exact ⟨s,hs,(supports_prod.mp h).1.place (supports_prod.mp h).2⟩

theorem Ivl.supports_iff (I : Ivl S) :
    Supports s I ↔ Supports s I.lo ∧ Supports s I.hi := by
  refine ⟨fun h => ⟨h.map lo (fun _ => rfl), h.map hi (fun _ => rfl)⟩, ?_⟩
  exact fun ⟨hl,hu⟩ g hg => Ivl.ext (hl g hg) (hu g hg)

theorem Ivl.supported {S : RawSpace A} (I : Ivl S) : Supported I := by
  obtain ⟨s,hs,h⟩ := I.lo.supported.prod I.hi.supported
  exact ⟨s,hs,I.supports_iff.mpr (supports_prod.mp h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
