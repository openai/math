module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Desk
public import OAI.NumberTheory.Langlands.WireSys.EvSpec

import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
/-! Hot cut by `expose`, eventually gives every requested chart. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open Filter Topology WireSys Diagonal

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S} {M : PackOn J K}
variable {P H : WireSys K} {A : Stock K.op S}

variable (g : Console M.op P.op A)
variable {X : K}

/-- Read a raw positive map, chart by chart. -/
def report {R T : WireSys K} (M' : R.Amplifier M T)
    (f : ∀ {X}, P.pred X → R.pred X)
    (x : A.sys.pred X.op) : T.pred X :=
  g.expose (fun p => M'.base (f ((P.toOp _).symm p)))
    (fun i p => M'.close i (f ((P.toOp (M.bat i ⊗ₒ X)).symm p))) x

theorem report_blank {R T : WireSys K} (M' : R.Amplifier M T)
    (f : ∀ {X}, P.pred X → R.pred X) (x : P.pred X) :
    report g M' f (blank g x) = M'.base (f x) :=
  g.expose_base _ _ _

theorem shut_install {i j k} (s : J.Split i j k)
    (x : P.pred (M.bat j ⊗ₒ X)) :
    shut g k (M.install P s x) = shut g j x := by
  unfold shut
  erw [M.install_op P s x]
  exact g.amp.close_install ..

theorem shut_lcyl (i : J.Chart) (x : P.pred X) :
    shut g i (P.ten.lcyl (M.bat i) x) = blank g x := by
  unfold shut
  erw [P.toOp_lcyl (M.bat i) x]
  exact g.amp.close_lcyl ..

theorem shut_injective (i : J.Chart) :
    Function.Injective (shut g i (X := X)) :=
  (g.amp.close_injective i).comp (P.toOp _).injective

variable {I : Type*} {l : Filter I} {R T : I → WireSys K}
  (m : ∀ z, (R z).Amplifier M (T z))
  {f : ∀ z, ∀ {X}, P.pred X → (R z).pred X}

private theorem via (hf : EvSpec l f) {i j k} (s : J.Split i j k)
    (x : P.pred (M.bat j ⊗ₒ X)) :
    ∀ᶠ z in l, (m z).close k (X := X) (f z (M.install P s x)) = (m z).close j (f z x) := by
  filter_upwards [hf.lcyl (M.bat i) x,
    hf.map_iso (M.prepend s X) (P.ten.lcyl (M.bat i) x)] with z hl hm
  rw [PackOn.install, hm, hl]
  exact (m z).close_install ..

theorem report_shut (hf : EvSpec l f) (i)
    (x : P.pred (M.bat i ⊗ₒ X)) :
    ∀ᶠ z in l, report g (m z) (f z) (shut g i x) = (m z).close i (f z x) := by
  by_cases he : ∃ p, g.amp.base p = shut g i x
  · obtain ⟨p,hp⟩ := he
    obtain ⟨p,rfl⟩ := (P.toOp X).surjective p
    have h : P.ten.lcyl (M.bat i) p = x := shut_injective g i ((shut_lcyl g i p).trans hp)
    subst x
    filter_upwards [hf.lcyl (M.bat i) p] with z he
    rw [shut_lcyl, report_blank, he, Amplifier.close_lcyl]
  · let v := g.view (shut g i x)
    let y := (P.toOp (M.bat v.idx ⊗ₒ X)).symm v.cut
    obtain ⟨k,ha,hb⟩ := ((J.eventually_le v.idx).and (J.eventually_le i)).exists
    obtain ⟨_,s⟩ := J.exists_prefix ha
    obtain ⟨_,t⟩ := J.exists_prefix hb
    have e : M.install P s y = M.install P t x := by
      apply shut_injective g k
      rw [shut_install, shut_install]
      exact v.eq
    filter_upwards [via m hf s y, via m hf t x] with z hs ht
    rw [report, g.expose_view _ _ _ he]
    exact hs.symm.trans (e ▸ ht)

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Cloud} [B.Central] [LengthComplete B.C] {r : Showroom.Stage B}
variable {G : TFun K B.N} {k : r.door.Knob G M} (hk : k.Firm)

/-- Mark without requiring an actual specialization on the wing side. -/
def mark (hk : k.Firm)
    (p : ∀ {X}, P.pred X → (Wing r G).pred X) {d : ℝ} (hd : 0 < d) :
    Seal P A (desk hk hd) where
  pos x := (raise r G hd).sp (p x)
  hot := report g (k.amp hd) (fun x => (lower r G hd).sp (p x))

theorem mark_blank (p : ∀ {X}, P.pred X → (Wing r G).pred X) {d : ℝ} (hd : 0 < d)
    (x : P.pred X) :
    (mark g hk p hd).hot (blank g x) = (mark g hk p hd).pos x := by
  dsimp only [mark]
  erw [report_blank, k.base]; rfl

theorem mark_shut {p : ∀ _ : I, ∀ {X}, P.pred X → (Wing r G).pred X}
    (hp : EvSpec l p)
    {w : I → ℝ} (pos : ∀ z, 0 < w z) (i) (x : P.pred (M.bat i ⊗ₒ X)) :
    ∀ᶠ z in l, (mark g hk (p z) (pos z)).hot (shut g i x) =
      (desk hk (pos z)).decode i ((mark g hk (p z) (pos z)).pos x) := by
  filter_upwards [report_shut g (fun z => k.amp (pos z))
    (hp.post (fun z => lower r G (pos z))) i x] with z h
  exact h.trans ((hk i X).choose_spec.decode ..)

theorem mark_eq_postmark (p : P.Spec (Wing r G)) {d : ℝ} (hd : 0 < d) (x : A.sys.pred X.op) :
    (mark g hk p.sp hd).hot x = (postmark hk g p hd).hot x := by
  obtain ⟨j,q,rfl⟩ := (eventually_shut g x).exists
  rw [postmark_shut]
  exact eventually_pure.mp <|
    mark_shut g hk (.all (pure ()) (fun _ => p)) (fun _ => hd) j q

variable {Mth : Type} {U : UFrame Mth} {w : Mth → ℝ} (pos : ∀ z, 0 < w z)

theorem mark_carries {p : ∀ _ : Mth, ∀ {X}, P.pred X → (Wing r G).pred X}
    (hp : EvSpec U.f p)
    (inc : H.Emb P)
    (hdist : ∀ {X} (x y : H.pred X),
      Tendsto (fun z =>
        dist ((raise r G (pos z)).sp (p z (inc x))) ((raise r G (pos z)).sp (p z (inc y))))
        U.f (𝓝 (dist x y))) :
    Carries U g inc (fun z => mark g hk (p z) (pos z)) where
  legacy L := by
    let f := ((hp.post (fun z => raise r G (pos z))).lift L).comp inc.spec
    exact ⟨f.isoEmb (fun x y => tendsto_nhds_unique (L.tendsto_dist ..) (hdist x y)), fun _ => rfl⟩
  decoded i _ x := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mark_shut g hk hp pos i (inc x)] with z h
    simp [h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
