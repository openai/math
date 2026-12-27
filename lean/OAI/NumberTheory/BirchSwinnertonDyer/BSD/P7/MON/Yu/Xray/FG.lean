module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Probe

/-!
# Contact-test certificate: G2, F4

Generated proof data. To order the candidate masks, try probes with
denominators 1, 2, and 3. For each probe, form the orbit of its hit mask
under simple reflections. Choose the first probe for which one remaining
candidate uniquely minimizes the intersection size over that orbit
and the original hit mask attains the minimum. Remove that candidate
and repeat. `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Cleared.sound` proves that the
verified certificate implies the contact test.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.MON.Yu.Xray.G2

open Format _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Tree

/-! ## Rays -/

noncomputable def coords : ℕ → ℕ :=
  B 3 (B 1 (K 0x203) <| B 2 (K 0x103) <| K 0x102) <| B 4 (K 0x101) <| B 5 (K 0x1) <| K 0x100

noncomputable def rows : ℕ → ℕ :=
  B 3 (B 1 (K 0x10402030500) <| B 2 (K 0x203040105) <| K 0x50304020001) <|
  B 4 (K 0x203040105) <| B 5 (K 0x10402030500) <| K 0x50304020001

noncomputable def b : Book where
  n := 2
  m := 6
  coord := table coords
  perm := table rows
  seed := bytes 0x504
  step := bytes 0x10001000001
  parent := bytes 0x4030501
  weight := weights 2

theorem sorted : b.sorted = true := by decide +kernel
theorem atom : b.atom = true := by decide +kernel
theorem bounded : b.bounded = true := by decide +kernel
theorem simple : b.simple = true := by decide +kernel
theorem ascent : b.ascent = true := by decide +kernel

/-! ## Candidate list and probes -/

noncomputable def entries : ℕ → ℕ :=
  B 2 (B 1 (K 0x11) <| K 0x23) <| B 3 (K 0x1c) <| K 0x3f

noncomputable def d : Index := ⟨4, entries⟩

noncomputable def hits1 : ℕ → ℕ :=
  B 1 (K 0x10) <| B 2 (K 0x8) <| K 0x4

noncomputable def edges1 : ℕ → ℕ :=
  B 1 (K 0x100) <| B 2 (K 0x2) <| K 0x201

noncomputable def p1 : Probe where
  top := bytes 0x100
  den := 3
  size := 3
  mask k := bit (hits1 k)
  next := table edges1

noncomputable def probes : ℕ → Probe :=
  B 2 (B 1 (K center) <| K p1) <| B 3 (K center) <| K center

theorem pivots : panel b d probes = true := by decide +kernel

/-! ## Coverage -/

noncomputable def page0 : Page where
  start := ⟨0x0, 0x0⟩
  out := []
  tree :=
    fork 0
      (fork 1
         (P b 0 1 <| fork 2 (P b 0 2 <| P b 1 2 <| leaf 3) <| N 0 3 <| N 1 4 <| leaf 1) <|
       N 0 5 <| fork 2 (P b 0 2 <| clash 2 0) <| N 0 3 <| fork 4 (leaf 0) <| thinBytes 0 0x300 0x2) <|
    fork 1 (rise 0 [2]) <|
    fork 2
      (fork 3 (P b 2 3 <| N 3 5 <| leaf 2) <| N 2 4 <| fork 5 (rise 0 [1]) <| thinBytes 0 0x200 0x1) <|
    fork 3 (rise 2 [0]) <| fork 4 (rise 2 [1]) <| thinBytes 0 0x1 0x0

theorem ok0 : page0.ok b d = true := by decide +kernel

theorem cover0 : Cover b d page0.start :=
  page0.close ok0 .nil

public theorem cleared : Cleared 2 :=
  ⟨b, rfl, ⟨sorted, atom, bounded, simple, ascent⟩, d, cover0, probes, pivots⟩

end BSD.P7.MON.Yu.Xray.G2

namespace BSD.P7.MON.Yu.Xray.F4

open Format _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Tree

/-! ## Rays -/

noncomputable def coords : ℕ → ℕ :=
  B 12
    (B 6
       (B 3 (B 1 (K 0x2030402) <| B 2 (K 0x1030402) <| K 0x1020402) <|
        B 4 (K 0x1020302) <| B 5 (K 0x1020202) <| K 0x1020301) <|
     B 9 (B 7 (K 0x1010202) <| B 8 (K 0x1020201) <| K 0x10202) <|
     B 10 (K 0x1010201) <| B 11 (K 0x1020200) <| K 0x10201) <|
  B 18
    (B 15 (B 13 (K 0x1010101) <| B 14 (K 0x1010200) <| K 0x10101) <|
     B 16 (K 0x10200) <| B 17 (K 0x1010100) <| K 0x101) <|
  B 21 (B 19 (K 0x10100) <| B 20 (K 0x1010000) <| K 0x1) <|
  B 22 (K 0x100) <| B 23 (K 0x10000) <| K 0x1000000

noncomputable def rows : ℕ → ℕ :=
  B 12
    (B 6
       (B 3
          (B 1 (K 0x1161514021211030f0e04050b060708090a0c0d10131700) <|
           B 2 (K 0x215141303111004050d0c0708090a0b060e0f12160117) <|
           K 0x1701031400120510060e080c090a0b0d070f110415021613) <|
        B 4 (K 0x17161505131207100f090d0b0c0a0e001101140203040608) <|
        B 5 (K 0x1706030708121110010c000e0b0a09131416050415020f0d) <|
        K 0x171607031309110b000e010c1002120815060504140a0d0f) <|
     B 9
       (B 7 (K 0x804150913030c10020e0d110b00141707060516120f010a) <|
        B 8 (K 0x17000514010c030e0f100d120b0409080706150a11021316) <|
        K 0x616150b04120e030f11020c1401090807170513100d0a00) <|
     B 10 (K 0x2000c14130510110f0306150b0a0908070d12040e170116) <|
     B 11 (K 0x170d15070f100512130e160c0b0a09011400110403020806) <|
     K 0x2160e140111120508150d030b0a090f070610040c171300) <|
  B 18
    (B 15
       (B 13 (K 0x416091006071114000e0d0c030a1508121305170b02010f) <|
        B 14 (K 0xf0a10091312111517050d0c0b16140207060e0003080104) <|
        K 0x4080b12131411070f0e010c150a03161006051709020d00) <|
     B 16 (K 0xd16120b0a1511100f0e17051413090807020c0103060400) <|
     B 17 (K 0xa16150c0d1209100f071314051711000e060b0403020108) <|
     K 0x17081415060b11090f0e0d0c1202101603130504070a0100) <|
  B 21
    (B 19 (K 0xa0f150e13120b1016140d07111705080c01090403020600) <|
     B 20 (K 0x1617101413120c150a0e0d11070f09040b06050803000102) <|
     K 0x17161114130e150c081206100b04090f070d030a05020100) <|
  B 22 (K 0x170f15110d121410160b13090e0a0c080506070203040100) <|
  B 23 (K 0x1316121417150e100f110a0c0b0d07080904050603010200) <|
  K 0x17131514161011120d0c0f0e090a0b060708050403020001

noncomputable def b : Book where
  n := 4
  m := 24
  coord := table coords
  perm := table rows
  seed := bytes 0x17161514
  step := bytes 0x30201000202000301000100010201000200010000010203
  parent := bytes 0x17151512161213100e0d0c0f090d070a05040201
  weight := weights 4

theorem sorted : b.sorted = true := by decide +kernel
theorem atom : b.atom = true := by decide +kernel
theorem bounded : b.bounded = true := by decide +kernel
theorem simple : b.simple = true := by decide +kernel
theorem ascent : b.ascent = true := by decide +kernel

/-! ## Candidate list and probes -/

noncomputable def entries : ℕ → ℕ :=
  B 8
    (B 4 (B 2 (B 1 (K 0x408101) <| K 0x250008) <| B 3 (K 0x240101) <| K 0x418109) <|
     B 6 (B 5 (K 0x250109) <| K 0xb20003) <| B 7 (K 0x364801) <| K 0xd80007) <|
  B 12 (B 10 (B 9 (K 0x658109) <| K 0x519929) <| B 11 (K 0xd80a87) <| K 0xc8a557) <|
  B 14 (B 13 (K 0x375aa8) <| K 0x77dba9) <| B 15 (K 0xeda55f) <| K 0xffffff

noncomputable def d : Index := ⟨16, entries⟩

noncomputable def hits1 : ℕ → ℕ :=
  B 6
    (B 3 (B 1 (K 0xb204bc) <| B 2 (K 0x1c626a) <| K 0xe38ca) <|
     B 4 (K 0x519929) <| B 5 (K 0x2968e2) <| K 0xa05e1c) <|
  B 9 (B 7 (K 0x43c389) <| B 8 (K 0x870e34) <| K 0x6493a1) <|
  B 10 (K 0x955494) <| B 11 (K 0x3b3242) <| K 0x76c901

noncomputable def edges1 : ℕ → ℕ :=
  B 6
    (B 3 (B 1 (K 0x10000) <| B 2 (K 0x3000201) <| K 0x6050104) <|
     B 4 (K 0x1030603) <| B 5 (K 0x8070402) <| K 0x5020507) <|
  B 9 (B 7 (K 0x2060308) <| B 8 (K 0x7040905) <| K 0x4080806) <|
  B 10 (K 0x90a0709) <| B 11 (K 0xb090a0a) <| K 0xa0b0b0b

noncomputable def p1 : Probe where
  top := bytes 0x10000
  den := 2
  size := 12
  mask k := bit (hits1 k)
  next := table edges1

noncomputable def hits2 : ℕ → ℕ :=
  B 1 (K 0xd8afd7) <| B 2 (K 0xcaf577) <| K 0xeda55f

noncomputable def edges2 : ℕ → ℕ :=
  B 1 (K 0x100) <| B 2 (K 0x1010002) <| K 0x2020201

noncomputable def p2 : Probe where
  top := bytes 0x100
  den := 2
  size := 3
  mask k := bit (hits2 k)
  next := table edges2

noncomputable def hits3 : ℕ → ℕ :=
  B 6
    (B 3 (B 1 (K 0x76c901) <| B 2 (K 0x3b3242) <| K 0x955494) <|
     B 4 (K 0x870e34) <| B 5 (K 0xa05e1c) <| K 0x2968e2) <|
  B 9 (B 7 (K 0xe38ca) <| B 8 (K 0x6493a1) <| K 0x1c626a) <|
  B 10 (K 0x43c389) <| B 11 (K 0xb204bc) <| K 0x519929

noncomputable def edges3 : ℕ → ℕ :=
  B 6
    (B 3 (B 1 (K 0x1000000) <| B 2 (K 0x20101) <| K 0x2010302) <|
     B 4 (K 0x3050204) <| B 5 (K 0x4060403) <| K 0x7030506) <|
  B 9 (B 7 (K 0x9040805) <| B 8 (K 0x5070709) <| K 0xb0a0608) <|
  B 10 (K 0x6090b07) <| B 11 (K 0xa080a0a) <| K 0x80b090b

noncomputable def p3 : Probe where
  top := bytes 0x1000000
  den := 2
  size := 12
  mask k := bit (hits3 k)
  next := table edges3

noncomputable def probes : ℕ → Probe :=
  B 8
    (B 4 (B 2 (B 1 (K p1) <| K p2) <| B 3 (K center) <| K p1) <|
     B 6 (B 5 (K p2) <| K center) <| B 7 (K p2) <| K center) <|
  B 12 (B 10 (B 9 (K center) <| K p1) <| B 11 (K center) <| K p3) <|
  B 14 (B 13 (K center) <| K p2) <| B 15 (K center) <| K center

theorem pivots : panel b d probes = true := by decide +kernel

/-! ## Coverage -/

noncomputable def page0 : Page where
  start := ⟨0x0, 0x0⟩
  out := []
  tree :=
    fork 0
      (fork 1
         (P b 0 1 <|
          fork 2
            (P b 0 2 <| P b 1 2 <|
             fork 3
               (P b 0 3 <|
                P b 1 3 <| P b 2 3 <| P b 3 0 <| P b 1 8 <| P b 0 10 <| P b 2 6 <| P b 1 15 <| P b 0 4 <|
                fork 5
                  (P b 0 5 <| P b 1 5 <| P b 2 5 <| P b 3 5 <| P b 3 12 <| P b 1 11 <| P b 0 7 <| leaf 15) <|
                N 0 12 <| N 1 14 <| N 2 17 <| N 3 7 <| N 0 9 <| N 1 11 <| N 3 20 <| leaf 14) <|
             N 0 16 <| N 1 18 <| N 2 21 <|
             fork 4
               (P b 0 4 <| P b 1 4 <| P b 2 13 <| P b 1 8 <| P b 0 10 <| fork 5 (rise 3 [20]) <|
                N 0 12 <| N 1 14 <| N 2 17 <| fork 7 (rise 3 [17]) <| N 0 9 <| N 1 11 <| N 4 20 <| leaf 11) <|
             N 0 13 <| N 1 15 <| N 2 6 <| N 0 10 <| N 1 8 <| fork 5 (rise 3 [20]) <| N 0 12 <| N 1 14 <|
             N 2 17 <| fork 7 (P b 0 7 <| P b 1 7 <| fork 20 (leaf 10) <| thinBytes 0 0x100 0x2) <|
             N 0 9 <| N 1 11 <| fork 20 (leaf 7) <| thinBytes 0 0x100 0x2) <|
          N 0 19 <| N 1 22 <|
          fork 3 (P b 0 3 <| P b 1 3 <| P b 3 0 <| P b 1 8 <| rise 2 [17]) <| N 0 16 <| N 1 18 <|
          fork 4 (rise 2 [21]) <| N 0 13 <| N 1 15 <| fork 5 (rise 3 [20]) <| N 0 12 <| N 1 14 <|
          fork 6 (P b 0 6 <| rise 2 [17]) <| N 0 10 <| N 1 8 <| fork 7 (rise 3 [17]) <| N 0 9 <|
          N 1 11 <| fork 17 (fork 20 (P b 17 20 <| leaf 5) <| N 17 21 <| thinBytes 0 0x300 0x20003) <|
          fork 20 (rise 17 [21]) <| thinBytes 0 0x20000 0x3) <|
       N 0 23 <| fork 2 (rise 1 [22]) <| N 0 19 <|
       fork 3
         (P b 0 3 <| P b 3 0 <| N 3 4 <| N 0 13 <| N 3 6 <| N 0 10 <|
          fork 5
            (P b 0 5 <| P b 3 5 <| P b 3 12 <| P b 5 0 <|
             fork 7
               (P b 0 7 <| P b 3 7 <| P b 3 9 <| P b 5 7 <| P b 5 9 <| P b 7 0 <| leaf 13) <|
             N 0 9 <|
             N 3 14 <| N 3 17 <| N 5 18 <| N 5 21 <| fork 22 (leaf 9) <| thinBytes 1 0x20000 0x1000100) <|
          N 0 12 <| N 3 11 <| N 3 20 <| fork 7 (rise 5 [21]) <| N 0 9 <| N 3 14 <| N 3 17 <|
          fork 15
            (fork 18 (P b 15 18 <| P b 18 15 <| leaf 8) <|
             N 15 21 <| fork 22 (leaf 3) <| thinBytes 1 0x20000 0x1000100) <|
          fork 18 (N 18 22 <| fork 21 (leaf 4) <| thinBytes 0 0x200 0x20001) <|
          fork 21 (rise 18 [15]) <| thinBytes 0 0x100 0x1000001) <|
       N 0 16 <| fork 4 (rise 1 [15]) <| N 0 13 <| fork 5 (rise 3 [20]) <|
       N 0 12 <| fork 6 (rise 1 [18]) <| N 0 10 <| fork 7 (rise 3 [17]) <| N 0 9 <|
       fork 8
         (fork 11 (rise 5 [16]) <| N 8 20 <| fork 14 (rise 7 [16]) <| N 8 17 <|
          fork 15
            (fork 18 (rise 7 [12]) <| N 15 21 <| fork 22 (leaf 0) <| thinBytes 1 0x20000 0x1000100) <|
          fork 18 (N 18 22 <| fork 21 (leaf 2) <| thinBytes 0 0x200 0x20001) <|
          fork 21 (rise 18 [15]) <| thinBytes 0 0x100 0x1000001) <|
       fork 11
         (N 11 15 <|
          fork 14
            (P b 11 14 <| N 14 22 <| fork 17 (P b 11 17 <| P b 14 18 <| leaf 6) <|
             N 11 18 <| N 14 20 <| thinBytes 0 0x20000 0x1000002) <|
          N 11 21 <| fork 17 (rise 14 [22]) <| N 11 18 <|
          fork 20 (fork 22 (rise 8 [14]) <| thinBytes 1 0x1000100 0x20000) <| thinBytes 0 0x100 0x2) <|
       fork 14 (rise 11 [21]) <| fork 15 (rise 8 [11]) <| fork 17 (rise 11 [18]) <|
       fork 18 (rise 11 [17]) <| fork 20 (rise 11 [8]) <| thinBytes 0 0x1000000 0x1) <|
    fork 1 (rise 0 [23]) <| fork 2 (rise 0 [19]) <|
    fork 3
      (N 3 4 <| N 3 6 <| N 3 8 <|
       fork 5
         (P b 3 5 <| N 5 10 <| N 5 13 <| N 5 15 <|
          fork 7
            (P b 3 7 <| P b 5 7 <| N 7 19 <| N 7 22 <|
             fork 9
               (P b 3 9 <| P b 5 9 <| P b 7 14 <| P b 5 16 <| P b 3 11 <| N 9 23 <| leaf 12) <|
             N 3 14 <| N 5 18 <|
             N 7 12 <| N 3 11 <| N 5 16 <| fork 23 (rise 0 [1]) <| thinBytes 2 0x2000000 0x10000) <|
          N 3 17 <|
          N 5 21 <| fork 9 (rise 7 [22]) <| N 3 14 <| N 5 18 <| fork 11 (rise 7 [19]) <| N 3 12 <|
          N 5 16 <| fork 19 (rise 0 [2]) <| fork 22 (rise 0 [7]) <| thinBytes 1 0x30000 0x200) <|
       N 3 20 <|
       fork 7 (rise 5 [21]) <| N 3 17 <| fork 9 (rise 5 [18]) <| N 3 14 <| fork 10 (rise 0 [6]) <|
       fork 11 (rise 5 [16]) <| N 3 12 <| fork 13 (rise 0 [4]) <| fork 15 (rise 0 [5]) <|
       fork 16
         (N 16 19 <| N 16 23 <| fork 18 (N 18 22 <| fork 21 (leaf 1) <| thinBytes 0 0x20001 0x200) <|
          fork 21 (rise 18 [15]) <| thinBytes 0 0x1000001 0x100) <|
       fork 18 (rise 16 [10]) <|
       fork 19 (rise 0 [2]) <| fork 21 (rise 16 [13]) <| thinBytes 0 0x200 0x3) <|
    fork 4 (rise 0 [13]) <| fork 5 (rise 3 [20]) <|
    fork 6 (rise 0 [10]) <| fork 7 (rise 3 [17]) <| fork 8 (rise 0 [3]) <|
    fork 9 (rise 3 [14]) <| fork 10 (rise 0 [6]) <| fork 11 (rise 3 [12]) <|
    fork 12 (rise 3 [11]) <| fork 13 (rise 0 [4]) <| fork 14 (rise 3 [9]) <|
    fork 15 (rise 0 [5]) <| fork 16 (rise 3 [0]) <| fork 17 (rise 3 [7]) <|
    fork 18 (rise 3 [1]) <| fork 19 (rise 0 [2]) <| fork 20 (rise 3 [5]) <| thinBytes 0 0x1 0x0

theorem ok0 : page0.ok b d = true := by decide +kernel

theorem cover0 : Cover b d page0.start :=
  page0.close ok0 .nil

public theorem cleared : Cleared 4 :=
  ⟨b, rfl, ⟨sorted, atom, bounded, simple, ascent⟩, d, cover0, probes, pivots⟩

end BSD.P7.MON.Yu.Xray.F4

end OAI.NumberTheory.BirchSwinnertonDyer
